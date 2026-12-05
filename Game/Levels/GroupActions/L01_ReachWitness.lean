import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 1
Title "一次操作进入轨道"
Introduction "对称神殿的机关可以通过旋转、翻转或其他可逆操作改变状态。题面将所有操作组成一个群 G，将机关的状态组成类型 X。\n\n`MulAction G X` 表示 G 在 X 上的群作用，`g • x` 表示对状态 x 执行操作 g。`orbit G x` 是从 x 出发能够到达的全部状态。现在已经知道具体的操作 g，请证明目标状态 y 确实可达。"

Statement {G X : Type*} [Group G] [MulAction G X] (g : G) (x y : X) (h : g • x=y) : y ∈ orbit G x := by
  Hint "展开轨道成员关系后，需要给出一个群元素及其作用结果的等式。"
  Hint (hidden := true) "`exact ⟨g,h⟩`。"
  exact ⟨g,h⟩

Conclusion "轨道成员关系是一项存在性声明，需要提供能够将起点变成目标的操作。"

/-- 指定状态在所有群元素作用下可到达的点。 -/
DefinitionDoc MulAction.orbit as "MulAction.orbit" in "群与环"

/-- 可以用一个群元素作为可达性的证据。 -/
TheoremDoc MulAction.mem_orbit_iff as "MulAction.mem_orbit_iff" in "群作用与指数"
NewDefinition MulAction.orbit
NewTheorem MulAction.mem_orbit_iff
