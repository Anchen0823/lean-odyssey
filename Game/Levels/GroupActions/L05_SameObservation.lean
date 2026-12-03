import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 5
Title "两个操作何时无法分辨"
Introduction "把 a 与 b 在 x 上的观测相同转化成相对操作属于 x 的稳定子。"

Statement {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x := by
  Hint "先把稳定子成员关系改写成不动点等式。"
  Hint (hidden := true) "可在等式两边同时作用 a 或它的逆。"
  change a • x=b • x ↔ (a⁻¹*b) • x=x
  rw [mul_smul]
  constructor
  · intro same
    rw [← same,inv_smul_smul]
  · intro same
    calc
      a • x = a • (a⁻¹ • (b • x)) := congrArg (fun y : X => a • y) same.symm
      _ = b • x := smul_inv_smul _ _

Conclusion "一个观测的所有操作由稳定子控制。"

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
theorem OdysseyAction.collision {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x :=
  MyGame.GroupActions.level5 a b x

/-- 两个群元素在一点上作用相同，当且仅当相对位移属于该点稳定子。 -/
TheoremDoc OdysseyAction.collision as "OdysseyAction.collision" in "群作用与指数"

/-- 先施加逆操作再施加原操作会回到原点。 -/
TheoremDoc smul_inv_smul as "smul_inv_smul" in "群作用与指数"
NewTheorem OdysseyAction.collision smul_inv_smul
