import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 2
Title "像不能大于输入空间"
Introduction "工程师想建立一个与具体维数无关的规格：线性装置输出的独立自由度不能超过输入的自由度。\n\n秩–零化度定理将输入维数写成像维数与核维数之和。由于维数是自然数，核维数不能为负。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) : finrank K (range f) ≤ finrank K V := by
  Hint "先取得 `f.finrank_range_add_finrank_ker`。"
  Hint (hidden := true) "维数是自然数，将这个等式交给 `omega` 即可。"
  have count := f.finrank_range_add_finrank_ker
  omega

Conclusion "线性映射的秩至多等于定义域维数。输出空间即使很大，实际能够到达的像仍受到输入自由度的限制。"
