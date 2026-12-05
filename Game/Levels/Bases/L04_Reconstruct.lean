import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 4
Title "由有限坐标恢复向量"
Introduction "工程师只保存了向量 x 在基 b 下的全部坐标，原来的向量记录已经损坏。他希望从这份坐标表恢复 x。\n\n将每个系数 `b.repr x i` 乘上对应的基向量 `b i`，再对所有 i 求和。每一项都是 V 中的向量，而不是标量 K 中的数。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) : (∑ i, b.repr x i • b i) = x := by
  Hint "目标正是基的向量重建公式，检查 `b.sum_repr x` 的等式方向。"
  Hint (hidden := true) "`exact b.sum_repr x`。"
  exact b.sum_repr x

Conclusion "有限基提供完整的坐标表示。重建公式把坐标信息重新组合成原来的向量，为后面用基验证线性映射做好准备。"

/-- 把有限坐标的线性组合重新合成为原向量。 -/
TheoremDoc Module.Basis.sum_repr as "Module.Basis.sum_repr" in "维数与投影"
NewTheorem Module.Basis.sum_repr
