import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 2
Title "从可达操作恢复起点"
Introduction "若 y 可从 x 到达，给出从 y 回到 x 的群元素。\n\n相关练习：[一次操作进入轨道](../groupactions/1)。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : y ∈ orbit G x) : ∃ undo : G, undo • y=x := by
  Hint "先拆开 y 的可达证据。输入 `obtain ⟨g,rfl⟩ := h`。"
  Hint (hidden := true) "对原操作使用逆元素。"
  obtain ⟨g,rfl⟩ := h
  Hint (strict := true) "这一步可用 `inv_smul_smul`。先施加操作再施加其逆会回到原点。输入 `exact ⟨{g}⁻¹,inv_smul_smul {g} x⟩`。"
  exact ⟨g⁻¹,inv_smul_smul g x⟩

Conclusion "群作用的每条路径都能撤销。"

/-- 先施加操作再施加其逆会回到原点。 -/
TheoremDoc inv_smul_smul as "inv_smul_smul" in "群作用与指数"
NewTheorem inv_smul_smul
