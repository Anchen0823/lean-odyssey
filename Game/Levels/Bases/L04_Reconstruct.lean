import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 4
Title "由有限坐标恢复向量"
Introduction "将每个坐标乘上对应基向量并求和，核对重建公式的方向。\n\n相关练习：[缩放一个基向量](../bases/3)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) : (∑ i, b.repr x i • b i) = x := by
  Hint "每项是 V 中的向量，系数在 K 中。输入 `exact b.sum_repr x`。"
  Hint (hidden := true) "使用 b.sum_repr x，注意目标的和在左。"
  exact b.sum_repr x

Conclusion "有限基的坐标给出了向量的完整信息。"

/-- 把有限坐标的线性组合重新合成为原向量。 -/
TheoremDoc Module.Basis.sum_repr as "Module.Basis.sum_repr" in "维数与投影"
NewTheorem Module.Basis.sum_repr
