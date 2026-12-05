import Game.Levels.GroupActions.L05_SameObservation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 9
Title "挑战：何时能从状态辨认操作"
Introduction "维修师设计了一项身份检验：只记录群元素 g 对一个固定状态 x 的作用结果，并试图根据观测唯一恢复 g。\n\n这是独立综合挑战。题面要求证明，观测函数 `fun g : G => g • x` 是单射，当且仅当固定 x 的群元素只有单位元。"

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

Conclusion "如果稳定子包含非单位元，就会有不同操作产生相同的观测；若稳定子只有单位元，两个观测相同的操作之间的相对操作必为单位元，于是它们相等。"

/-- 相对元素的乘积为一当且仅当原元素相等。 -/
TheoremDoc inv_mul_eq_one as "inv_mul_eq_one" in "群作用与指数"

/-- 单位操作保持任意状态。 -/
TheoremDoc one_smul as "one_smul" in "群作用与指数"
NewTheorem inv_mul_eq_one one_smul
