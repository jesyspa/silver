// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.matchers.should.Matchers
import viper.silver.ast._
import viper.silver.ast.utility.Functions

class FunctionPreconditionCycleTests extends AnyFunSuite with Matchers {
  private def app(name: String): FuncApp = FuncApp(name, Seq.empty)(NoPosition, NoInfo, Bool, NoTrafos)

  private def function(name: String, line: Int = 1, pres: Seq[Exp] = Seq.empty,
                       posts: Seq[Exp] = Seq.empty, body: Option[Exp] = None): Function =
    Function(name, Seq.empty, Bool, pres, posts, body)(LineColumnPosition(line, 1))

  private def program(functions: Function*): Program =
    Program(Seq.empty, Seq.empty, functions, Seq.empty, Seq.empty, Seq.empty)()

  test("Program.check keeps legacy cycle members, diagnostic order and source positions") {
    val p = program(
      function("zFirst", 1, pres = Seq(And(app("bReturn"), app("dReturn"))()), body = Some(app("cBody"))),
      function("bReturn", 2, body = Some(app("aSecond"))),
      function("aSecond", 3, pres = Seq(app("zFirst"))),
      function("dReturn", 4, posts = Seq(app("zFirst"))),
      function("cBody", 5, pres = Seq(app("leaf")), body = Some(app("zFirst"))),
      function("leaf", 6, body = Some(app("leaf"))),
      function("self", 7, pres = Seq(app("self")))
    )

    val legacy = Functions.findFunctionCyclesVia(p, _.pres).toSeq
    legacy.map(_._1) shouldBe Seq("zFirst", "aSecond", "self")
    legacy.head._2 shouldBe Set("zFirst", "bReturn", "aSecond", "dReturn")
    val errors = p.check
    errors.map(_.pos) shouldBe Seq(1, 3, 7).map(LineColumnPosition(_, 1))
    errors.map(_.message) shouldBe legacy.map { case (name, members) =>
      s"Function $name recurses via its precondition: the cycle contains the function(s) ${members.mkString(", ")}"
    }
  }

  test("A single function with a missing body call reaches identifier checking") {
    val p = program(function("f", body = Some(app("missing"))))
    p.check.map(_.message) shouldBe Seq("No matching identifier missing found of type Function.")
  }

  test("Equal duplicate declarations keep only their precondition edges") {
    val f = function("f", pres = Seq(app("f")), body = Some(app("missing")))
    val duplicate = f.copy()(LineColumnPosition(2, 1), NoInfo, NoTrafos)
    Functions.findFunctionCyclesViaPreconditions(program(f, duplicate)).toSeq shouldBe Seq("f" -> Set("f"))
  }

  test("Malformed call graphs preserve the first missing vertex reported by legacy checking") {
    val p = program(
      function("f", body = Some(app("missingBody"))),
      function("g", pres = Seq(app("missingPre")))
    )
    val error = intercept[IllegalArgumentException](p.check)
    error.getMessage should include ("missingPre")
  }

  test("A deep call chain does not use the JVM stack for graph traversal") {
    val functions = Vector.tabulate(12000) { i =>
      function(s"f$i", pres = if (i == 11999) Seq.empty else Seq(app(s"f${i + 1}")))
    }
    Functions.findFunctionCyclesViaPreconditions(program(functions: _*)) shouldBe empty
  }
}
