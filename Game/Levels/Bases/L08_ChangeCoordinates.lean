import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 8
Title "挑战：把一组坐标翻译为另一组"
Introduction "高塔的两个楼层分别使用基 b 与 c。档案员保存了 x 在 c 下的坐标，还知道每个 c 基向量在 b 下的坐标，希望将记录转换为 b 坐标。\n\n这是独立挑战。请证明题面中的逐坐标换基公式，注意求和下标与输出下标所属的类型不同。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) {m : ℕ} (c : Module.Basis (Fin m) K V) (x : V) (i : Fin n) : b.repr x i = ∑ j, b.repr (c j) i * c.repr x j := by
  exact Eq.symm (b.sum_repr_mul_repr c x i)

Conclusion "先用 c 的基展开重建 x，再逐项读取 b 坐标，便得到换基公式。每一项的两个因子分别是 c 基向量在 b 中的坐标和 x 的 c 坐标。"

/-- 把另一组基的坐标代入线性组合以计算换基。 -/
TheoremDoc Module.Basis.sum_repr_mul_repr as "Module.Basis.sum_repr_mul_repr" in "维数与投影"
NewTheorem Module.Basis.sum_repr_mul_repr
