import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 5
Title "从输出容量得到核的下界"
Introduction "用输入和输出维数之差给出核维数的下界。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) : finrank K V - finrank K W ≤ finrank K (ker f) := by
  Hint "像空间包含在整个输出空间之内。"
  Hint (hidden := true) "把秩至多等于输出维数代入总维数公式。"
  have cap := (range f).finrank_le
  have balance := f.finrank_range_add_finrank_ker
  omega

Conclusion "输出维数不足时，至少有一个确定数量的自由度被消掉。"

/-- 子空间维数不超过整个空间的维数。 -/
TheoremDoc Submodule.finrank_le as "Submodule.finrank_le" in "秩与零化度"
NewTheorem Submodule.finrank_le
