import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 7
Title "从有限基读出维数"
Introduction "档案员找到了一组由 Fin n 编号的基，想由此确定整个向量空间的有限维数。\n\n`Module.finrank K V` 是 V 在 K 上的有限维数。有限基的指标类型有多少个元素，空间就有多少个基方向。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : Module.finrank K V = n := by
  Hint "`Module.finrank_eq_card_basis b` 将维数改写为基指标类型的基数。还需计算 `Fintype.card (Fin n)`。"
  Hint (hidden := true) "用 `simpa using Module.finrank_eq_card_basis b`。"
  simpa using Module.finrank_eq_card_basis b

Conclusion "维数不依赖具体基向量的选取，而等于任意有限基的基数。下一关将用不同的基描述同一个向量。"

/-- 有限基的指标基数等于空间的有限维数。 -/
TheoremDoc Module.finrank_eq_card_basis as "Module.finrank_eq_card_basis" in "维数与投影"
NewTheorem Module.finrank_eq_card_basis

/-- 以自然数表示的模的有限秩，在有限维向量空间中就是维数。 -/
DefinitionDoc Module.finrank as "Module.finrank" in "线性代数与矩阵"
NewDefinition Module.finrank
