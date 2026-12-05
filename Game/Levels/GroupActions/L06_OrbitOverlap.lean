import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 6
Title "相交的轨道相同"
Introduction "若 z 同时可从 x 与 y 到达，证明 x 和 y 的整条轨道相同。\n\n相关练习：[两个操作何时无法分辨](../groupactions/5)。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y z : X) (hx : z ∈ orbit G x) (hy : z ∈ orbit G y) : orbit G x=orbit G y := by
  Hint "先把 z 的轨道与 x 的轨道比较。"
  Hint (hidden := true) "同理比较 z 与 y 的轨道。 输入 `exact (orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hy)`。"
  exact (orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hy)

Conclusion "轨道构成状态空间的一个划分。"

/-- 比较两个轨道是否相同可以只检查一次可达性。 -/
TheoremDoc MulAction.orbit_eq_iff as "MulAction.orbit_eq_iff" in "群作用与指数"
NewTheorem MulAction.orbit_eq_iff
