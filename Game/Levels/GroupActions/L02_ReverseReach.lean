import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 2
Title "从可达操作恢复起点"
Introduction "机关从 x 变成了 y，档案员却只保存了 y 属于 x 的轨道这一证明。他希望找出一个能将机关恢复原状的操作。\n\n轨道成员证明中包含一个使 x 到达 y 的群元素。群中的每个操作都有逆，因此可以先提取原操作，再使用逆元素构造返回路径。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : y ∈ orbit G x) : ∃ undo : G, undo • y=x := by
  Hint "用 `obtain ⟨g,rfl⟩ := h` 取出原操作，并将 y 替换为 g • x。"
  Hint (hidden := true) "返回操作取 `g⁻¹`，其作用结果由 `inv_smul_smul g x` 给出。"
  obtain ⟨g,rfl⟩ := h
  exact ⟨g⁻¹,inv_smul_smul g x⟩

Conclusion "群作用中的可达性具有对称性。每条由群元素实现的路径，都可以通过执行逆操作撤销。"

/-- 先施加操作再施加其逆会回到原点。 -/
TheoremDoc inv_smul_smul as "inv_smul_smul" in "群作用与指数"
NewTheorem inv_smul_smul
