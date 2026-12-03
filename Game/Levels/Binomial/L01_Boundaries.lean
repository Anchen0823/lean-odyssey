import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 1
Title "杨辉三角的两条边"
Introduction "分别解释从 n 个元素中选零个和全选时的选择数。\n\n相关练习：[映射什么时候保留个数](../counting/7)。"

Statement (n : ℕ) : n.choose 0 = 1 ∧ n.choose n = 1 := by
  Hint "把两个计数问题拆开，各自只有一种方案。"
  Hint (hidden := true) "分别试用 Nat.choose_zero_right 和 Nat.choose_self。 输入 `exact ⟨Nat.choose_zero_right n, Nat.choose_self n⟩`。"
  exact ⟨Nat.choose_zero_right n, Nat.choose_self n⟩

Conclusion "两条边界提供递推所需的初值。"

/-- Nat.choose n k 计算 n 个不同元素的 k 元子集数。 -/
DefinitionDoc Nat.choose as "Nat.choose" in "有限集合与计数"
NewDefinition Nat.choose

/-- 选空集只有一种方法。 -/
TheoremDoc Nat.choose_zero_right as "Nat.choose_zero_right" in "组合计数"

/-- 选出全部元素只有一种方法。 -/
TheoremDoc Nat.choose_self as "Nat.choose_self" in "组合计数"
NewTheorem Nat.choose_zero_right Nat.choose_self
