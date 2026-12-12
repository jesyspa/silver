// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.

import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.matchers.should.Matchers
import viper.silver.ast._
import viper.silver.verifier.ConsistencyError

class TriggerCoverageTests extends AnyFunSuite with Matchers {
  private def check(vars: Seq[LocalVarDecl], triggers: Trigger*): Seq[ConsistencyError] =
    Exists(vars, triggers.toVector, TrueLit()())().check

  private def missing(v: LocalVarDecl): ConsistencyError =
    ConsistencyError(s"Variable ${v.name} is not mentioned in one or more triggers.", v.pos)

  private def noOccurrence(e: Exp): ConsistencyError =
    ConsistencyError(s"Trigger expression $e does not contain any quantified variable.", e.pos)

  test("an unused let initializer counts only as a syntactic occurrence") {
    val x = LocalVarDecl("x", Int)(LineColumnPosition(1, 1))
    val y = LocalVarDecl("y", Int)()
    val useX = LocalVar("x", Int)(LineColumnPosition(2, 1))
    val used = Let(y, useX, y.localVar)()
    val unused = Let(y, useX, IntLit(0)())()

    check(Seq(x), Trigger(Seq(used))()) shouldBe Seq.empty
    check(Seq(x), Trigger(Seq(unused))()) shouldBe Seq(missing(x))
  }

  test("a let-bound occurrence counts syntactically, but its declaration alone does not") {
    val x = LocalVarDecl("x", Int)()
    val shadow = LocalVarDecl("x", Int)(LineColumnPosition(2, 5))
    val used = Let(shadow, IntLit(0)(), shadow.localVar)()
    val unused = Let(shadow, IntLit(0)(), IntLit(1)())(LineColumnPosition(3, 1))

    check(Seq(x), Trigger(Seq(used, unused))()) shouldBe Seq(missing(x), noOccurrence(unused))
  }

  test("group coverage uses names but term coverage requires exact types") {
    val x = LocalVarDecl("x", Int)()
    val wrongType = LocalVar("x", Bool)(LineColumnPosition(2, 1))

    check(Seq(x), Trigger(Seq(wrongType))()) shouldBe Seq(noOccurrence(wrongType))
  }

  test("missing binder errors precede term errors and repeat for each failing group or term") {
    val x = LocalVarDecl("x", Int)(LineColumnPosition(1, 1))
    val y = LocalVarDecl("y", Int)(LineColumnPosition(1, 8))
    val first = IntLit(0)(LineColumnPosition(2, 1))
    val second = IntLit(1)(LineColumnPosition(3, 1))

    check(Seq(x, y), Trigger(Seq(first, first))(), Trigger(Seq(second, y.localVar))()) shouldBe Seq(
      missing(x), missing(x), missing(y), noOccurrence(first), noOccurrence(first), noOccurrence(second))
  }
}
