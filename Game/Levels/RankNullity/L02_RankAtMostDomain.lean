import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 2
Title "像不能大于输入空间"
Introduction "从秩与零化度的等式导出像的维数以源空间维数为上界。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) : finrank K (range f) ≤ finrank K V := by
  Hint "把输入维数换成两个自然数的和。"
  Hint (hidden := true) "剩下的差是非负的核维数。"
  have count := f.finrank_range_add_finrank_ker
  omega

Conclusion "秩与定义域维数的比较可以直接用于排除不可能的规格。"
