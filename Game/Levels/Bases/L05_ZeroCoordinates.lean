import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 5
Title "所有坐标为零"
Introduction "使用重建公式，把逐点坐标条件提升为向量等式。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) (hx : ∀ i, b.repr x i = 0) : x = 0 := by
  Hint "在和式中逐项利用 hx，零倍的向量都消失。"
  Hint (hidden := true) "将 x 用 b.sum_repr 反向展开，然后 simp [hx]。"
  rw [← b.sum_repr x]
  simp [hx]

Conclusion "只有零向量在所有基方向的系数都为零。"
