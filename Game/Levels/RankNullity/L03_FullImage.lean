import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 3
Title "从满射恢复完整输出维数"
Introduction "若线性映射能到达每个输出，计算其像相对于整个输出空间的维数。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : Function.Surjective f) : finrank K (range f)=finrank K W := by
  Hint "满射的像是整个目标空间。"
  Hint (hidden := true) "顶子空间和环境空间的维数相等。"
  rw [LinearMap.range_eq_top.mpr h]
  simp

Conclusion "满射能够覆盖整个目标维数。"

/-- 满射当且仅当像空间等于整个目标空间。 -/
TheoremDoc LinearMap.range_eq_top as "LinearMap.range_eq_top" in "秩与零化度"

/-- 顶子空间与环境空间具有相同有限维数。 -/
TheoremDoc finrank_top as "finrank_top" in "秩与零化度"
NewTheorem LinearMap.range_eq_top finrank_top
