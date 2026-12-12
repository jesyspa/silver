// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.

package viper.silver

import java.nio.file.Paths

import org.scalatest.funsuite.AnyFunSuite
import viper.silver.parser._
import viper.silver.parser.TypeHelper._

class PrimitiveSubstitutionTests extends AnyFunSuite {
  private def resolve(code: String): (PProgram, Boolean, FastMessaging.Messages) = {
    val program = new FastParser().parse(code, Paths.get("primitive-substitutions.vpr"))
    val resolver = Resolver(program)
    val success = resolver.run(warnAboutFunctionPermAmounts = true).isDefined
    (program, success, FastMessaging.sortmessages(resolver.messages))
  }

  test("long primitive histories preserve Bool purity and allow impure conjunctions") {
    val pure = List.fill(24)("x < x").mkString(" && ")
    val (program, success, messages) = resolve(
      s"""field f: Int
         |function p(x: Int): Bool { $pure }
         |predicate q(x: Int, r: Ref) { $pure && acc(r.f) }
         |""".stripMargin)

    assert(success, messages.mkString("\n"))
    val conjunction = program.functions.head.body.get.e.inner
    val bigConjunction = program.predicates.head.body.get.e.inner
    assert(conjunction.typ == Bool)
    assert(bigConjunction.typ == Impure)
  }

  test("a generic domain call still defaults underneath a primitive operator chain") {
    val chain = List.fill(24)("x").mkString(" + ")
    val (program, success, messages) = resolve(
      s"""domain D[T] { function undef(): T }
         |function p(x: Int): Bool { ($chain < x) && undef() == undef() }
         |""".stripMargin)

    assert(success, messages.mkString("\n"))
    val calls = program.functions.head.body.get.e.inner.deepCollect { case call: PCall => call }
    assert(calls.size == 2)
    assert(calls.forall(_.domainSubstitution.flatMap(_.get("T")).contains(Int)))
    assert(messages.size == 1)
    assert(!messages.head.error && messages.head.label.contains("unconstrained type parameter"))
  }

  test("a bad final operand is reported before a later result-type mismatch") {
    val chain = List.fill(24)("x").mkString(" + ")
    val a = s"function a(x: Int): Int { $chain + true }"
    val b = s"function b(x: Int): Bool { $chain }"
    val (_, success, messages) = resolve(s"$a\n$b\n")

    assert(!success)
    assert(messages.map(m => (m.line, m.column, m.error)) ==
      Seq((1, a.indexOf("true") + 1, true), (2, b.indexOf("{ x") + 3, true)))
    assert(messages.head.label.contains("`Bool`, expected `Int`"))
    assert(messages.last.label.contains("`Int`, expected `Bool`"))
  }

  test("a result mismatch reports the first surviving overloaded signature") {
    val chain = List.fill(24)("x").mkString(" + ")
    val (_, success, messages) = resolve(s"function f(x: Int): Ref { ($chain) / 2 }")

    assert(!success)
    assert(messages.size == 1 && messages.head.error)
    assert(messages.head.label.contains("`Perm`, expected `Ref`"))
  }

  test("composing distinct keys with identical hashes preserves binding order") {
    val left = PTypeSubstitution(Map.from(Seq("AaAa" -> Int, "AaBB" -> Bool) ++ (1 to 24).map(i => s"l$i" -> Int)))
    val right = PTypeSubstitution(Map.from(Seq("BBAa" -> Int, "BBBB" -> Bool) ++ (1 to 24).map(i => s"r$i" -> Int)))
    val expected = Map.from(left.iterator ++ right.iterator).iterator.toList

    val composed = PTypeSubstitutionInternal(left).compose(right).toOption.get.collapse
    assert(composed.iterator.toList == expected)
  }
}
