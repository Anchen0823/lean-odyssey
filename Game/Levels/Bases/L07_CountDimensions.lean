import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 7
Title "从有限基读出维数"
Introduction "把抽象有限维数转为基指标类型 Fin n 的基数。\n\n相关练习：[基向量决定线性映射](../bases/6)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : Module.finrank K V = n := by
  Hint "finrank_eq_card_basis 的结论是指标类型的基数等于维数或其反向，先看目标。输入 `simpa using Module.finrank_eq_card_basis b`。"
  Hint (hidden := true) "用 Module.finrank_eq_card_basis b，再化简 Fintype.card (Fin n)。"
  simpa using Module.finrank_eq_card_basis b

Conclusion "坐标编号的个数就是这个空间的维数。"

/-- 有限基的指标基数等于空间的有限维数。 -/
TheoremDoc Module.finrank_eq_card_basis as "Module.finrank_eq_card_basis" in "维数与投影"
NewTheorem Module.finrank_eq_card_basis

/-- 以自然数表示的模的有限秩，在有限维向量空间中就是维数。 -/
DefinitionDoc Module.finrank as "Module.finrank" in "线性代数与矩阵"
NewDefinition Module.finrank
