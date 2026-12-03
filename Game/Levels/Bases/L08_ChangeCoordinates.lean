import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 8
Title "挑战：把一组坐标翻译为另一组"
Introduction "将向量按基 c 展开，再用基 b 读取第 i 个坐标，得到换基的逐行公式。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) {m : ℕ} (c : Module.Basis (Fin m) K V) (x : V) (i : Fin n) : b.repr x i = ∑ j, b.repr (c j) i * c.repr x j := by
  exact Eq.symm (b.sum_repr_mul_repr c x i)

Conclusion "求和的第一项说明新基向量在旧基中的位置，第二项给出输入坐标。"

/-- 把另一组基的坐标代入线性组合以计算换基。 -/
TheoremDoc Module.Basis.sum_repr_mul_repr as "Module.Basis.sum_repr_mul_repr" in "维数与投影"
NewTheorem Module.Basis.sum_repr_mul_repr
