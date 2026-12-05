import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 5
Title "所有坐标为零"
Introduction "高塔的坐标读取器显示，向量 x 在所有基方向上的系数都为零。工程师想确认是否可能仍有某个非零位移未被记录。\n\n基的重建公式保证这些坐标足以恢复整个向量。把 x 写成各个基向量的线性组合，就可以使用逐坐标的零值条件。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) (hx : ∀ i, b.repr x i = 0) : x = 0 := by
  Hint "用 `b.sum_repr x` 反向改写 x，观察有限和中的每个系数。"
  Hint (hidden := true) "`rw [← b.sum_repr x]` 后，用 `simp [hx]` 逐项将系数化为零。"
  rw [← b.sum_repr x]
  simp [hx]

Conclusion "完整基上的全部零坐标只能对应零向量。如果观测仅包含部分坐标，就不一定能得出同样结论。"
