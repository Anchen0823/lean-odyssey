import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 1
Title "杨辉三角的两条边"
Introduction "组合迷宫的守门人用 `n.choose k` 记录从 n 枚不同钥匙中选 k 枚的方案数，不考虑选取顺序。\n\n先核验两个边界：不选任何钥匙，以及把所有钥匙都选上。目标是两个计数等式的合取。"

Statement (n : ℕ) : n.choose 0 = 1 ∧ n.choose n = 1 := by
  Hint "先把合取拆成两个目标，分别找对应的组合数边界定理。"
  Hint (hidden := true) "`Nat.choose_zero_right n` 和 `Nat.choose_self n` 分别给出两份证明，可以用 `⟨_, _⟩` 组合。"
  exact ⟨Nat.choose_zero_right n, Nat.choose_self n⟩

Conclusion "选零个与全选都只有一种方案，即空集与全集。杨辉三角的两侧都是 1，它们为中间各项的递推提供初值。"

/-- Nat.choose n k 计算 n 个不同元素的 k 元子集数。 -/
DefinitionDoc Nat.choose as "Nat.choose" in "有限集合与计数"
NewDefinition Nat.choose

/-- 选空集只有一种方法。 -/
TheoremDoc Nat.choose_zero_right as "Nat.choose_zero_right" in "组合计数"

/-- 选出全部元素只有一种方法。 -/
TheoremDoc Nat.choose_self as "Nat.choose_self" in "组合计数"
NewTheorem Nat.choose_zero_right Nat.choose_self
