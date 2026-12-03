import Game.Levels.GroupActions.L05_SameObservation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 9
Title "挑战：何时能从状态辨认操作"
Introduction "证明从一次观测可辨认出操作，当且仅当固定起点的每个群元素都是单位元。\n\n看清一次观测固定了哪个起点；结论谈的是在该起点可区分的所有操作。 需要回看相关练习时，可打开[计数状态与稳定操作](../groupactions/7)。"

Statement {G X : Type*} [Group G] [MulAction G X] (x : X) : Function.Injective (fun g : G => g • x) ↔ ∀ a : G, a ∈ stabilizer G x → a=1 := by
  constructor
  · intro unique a fixed
    apply unique
    change a • x=(1:G) • x
    rw [one_smul]
    exact fixed
  · intro onlyOne a b same
    have relative := (OdysseyAction.collision a b x).mp same
    exact inv_mul_eq_one.mp (onlyOne _ relative)

Conclusion "可辨识性由起点处的稳定子决定，即使同一群在别的点上产生不同的观测。"

/-- 相对元素的乘积为一当且仅当原元素相等。 -/
TheoremDoc inv_mul_eq_one as "inv_mul_eq_one" in "群作用与指数"

/-- 单位操作保持任意状态。 -/
TheoremDoc one_smul as "one_smul" in "群作用与指数"
NewTheorem inv_mul_eq_one one_smul
