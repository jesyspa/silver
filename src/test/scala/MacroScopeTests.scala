// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.

import java.nio.file.{Path, Paths}
import org.scalatest.funsuite.AnyFunSuite
import scala.util.Try
import viper.silver.ast.{FilePosition, SourcePosition}
import viper.silver.ast.utility.FileLoader
import viper.silver.parser.{FastParser, PCall, PLet}
import viper.silver.verifier.ParseError

class MacroScopeTests extends AnyFunSuite {
  private val main = Paths.get("macro-scope-main.vpr").toAbsolutePath
  private val imported = main.resolveSibling("macro-scope-import.vpr")

  private def withImport(source: String): FileLoader = new FileLoader {
    override def loadContent(path: Path): Try[String] = Try {
      require(path == imported, s"Unexpected import: $path")
      source
    }
  }

  test("equal expanded calls see names from imported occurrences at their declaration point") {
    val source =
      """import "macro-scope-import.vpr"
        |define bind(v) (let tmp == (v) in tmp)
        |define forward(v) bind(v)
        |field tmp$0: Int
        |method equal() { assert bind(1) == 1 }
        |method beforeDecl() { assert bind(2) == 2 }
        |method afterScope() { assert bind(3) == 3 }
        |method rewrittenEqual() { assert forward(1) == 1 }
        |method rewrittenNew() { assert forward(4) == 4 }
        |method opaqueOccurrence() { assert bind(5) == 5 }
        |method exportedLabel() { assert bind(6) == 6 }
        |method outerScope() { assert bind(7) == 7 }
        |""".stripMargin
    val other =
      """method elsewhere() {
        |  { var tmp: Int; assert bind(1) == 1 }
        |  { assert bind(2) == 2; var tmp: Int }
        |  assert bind(3) == 3
        |  { var tmp: Int; define unused bind(5) }
        |  { var tmp: Int; { assert bind(7) == 7 } }
        |}
        |method labels() { { label tmp } assert bind(6) == 6 }
        |""".stripMargin
    val expanded = new FastParser().parse(source, main, loader = withImport(other))
    assert(expanded.errors.isEmpty)
    val names = expanded.methods.map(m => m.idndef.name -> m.deepCollect { case l: PLet => l.variable.name }).toMap
    assert(names("equal") == Seq("tmp$1"))
    assert(names("beforeDecl") == Seq("tmp"))
    assert(names("afterScope") == Seq("tmp"))
    assert(names("rewrittenEqual") == Seq("tmp$1"))
    assert(names("rewrittenNew") == Seq("tmp"))
    assert(names("opaqueOccurrence") == Seq("tmp$1"))
    assert(names("exportedLabel") == Seq("tmp$1"))
    assert(names("outerScope") == Seq("tmp"))
  }

  test("invalid nested macro reports its arguments at the outer call position") {
    val source =
      """import "macro-scope-import.vpr"
        |define forward(v) bind(v, v)
        |method broken() {
        |  assert forward(1) == 1
        |}
        |""".stripMargin
    val expanded = new FastParser().parse(source, main, loader = withImport("define bind(v) (let tmp == (v) in tmp)"))
    val errors = expanded.errors.collect { case e: ParseError => e }
    assert(errors.size == 1)
    val error = errors.head
    assert(error.readableMessage.contains("Number of macro arguments does not match"))
    val pos = expanded.methods.head.body.get.deepCollect { case call: PCall => call.pos }.head
    assert(error.pos == SourcePosition(main, pos._1.asInstanceOf[FilePosition], pos._2.asInstanceOf[FilePosition]))
  }
}
