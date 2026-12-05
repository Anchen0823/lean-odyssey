import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 6
Title "相交的轨道相同"
Introduction "探险者从状态 x 和状态 y 出发，最终都能到达同一个状态 z。档案员想确定这两条轨道是否可能只有一部分重叠。\n\n群操作能够撤销，所以共享的状态 z 不只是一个交点，还可以作为连接两条轨道的共同起点。用轨道相等的判据分别处理两份可达性证明。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y z : X) (hx : z ∈ orbit G x) (hy : z ∈ orbit G y) : orbit G x=orbit G y := by
  Hint "`orbit_eq_iff.mpr hx` 和 `orbit_eq_iff.mpr hy` 分别给出与 z 的轨道有关的等式。"
  Hint (hidden := true) "将第一份等式反向，再通过 `.trans` 与第二份等式连接。"
  exact (orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hy)

Conclusion "群作用的轨道要么完全相同，要么不相交。它们由此将整个状态空间划分成若干互不重叠的可达区域。"

/-- 比较两个轨道是否相同可以只检查一次可达性。 -/
TheoremDoc MulAction.orbit_eq_iff as "MulAction.orbit_eq_iff" in "群作用与指数"
NewTheorem MulAction.orbit_eq_iff
