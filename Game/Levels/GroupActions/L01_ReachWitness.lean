import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 1
Title "一次操作进入轨道"
Introduction "知道某个操作 g 把 x 变成 y，为 y 可以从 x 到达给出显式见证。\n\n相关练习：[复合同态的核](../groupmaps/7)、[后处理使划分变粗](../partitions/7)。"

Statement {G X : Type*} [Group G] [MulAction G X] (g : G) (x y : X) (h : g • x=y) : y ∈ orbit G x := by
  Hint "轨道收集群中所有操作所得的状态。输入 `exact ⟨g,h⟩`。"
  Hint (hidden := true) "存在量词的见证可以直接取题中的 g。"
  exact ⟨g,h⟩

Conclusion "轨道成员关系记录的是可达性。"

/-- 指定状态在所有群元素作用下可到达的点。 -/
DefinitionDoc MulAction.orbit as "MulAction.orbit" in "群与环"

/-- 可以用一个群元素作为可达性的证据。 -/
TheoremDoc MulAction.mem_orbit_iff as "MulAction.mem_orbit_iff" in "群作用与指数"
NewDefinition MulAction.orbit
NewTheorem MulAction.mem_orbit_iff
