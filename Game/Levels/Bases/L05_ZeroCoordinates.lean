import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 5
Title "所有坐标为零"
Introduction "使用重建公式，把逐点坐标条件提升为向量等式。\n\n相关练习：[由有限坐标恢复向量](../bases/4)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) (hx : ∀ i, b.repr x i = 0) : x = 0 := by
  Hint "在和式中逐项利用 hx，零倍的向量都消失。输入 `rw [← b.sum_repr x]`。"
  Hint (hidden := true) "将 x 用 b.sum_repr 反向展开，然后 simp [hx]。"
  rw [← b.sum_repr x]
  Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [hx]`。"
  simp [hx]

Conclusion "只有零向量在所有基方向的系数都为零。"
