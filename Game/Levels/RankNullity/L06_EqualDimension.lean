import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 6
Title "等维时由唯一解推到存在解"
Introduction "这次输入空间和输出空间具有相同的有限维数，并且装置已经通过单射性验证。调度员希望为任意输出 y 找到一个对应输入。\n\n等维条件下，有限维线性映射的单射性与满射性等价。先把单射证据转换为满射证据，再对指定 y 使用它。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (eqdim : finrank K V=finrank K W) (h : Function.Injective f) (y : W) : ∃ x, f x=y := by
  Hint "查找 `LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim`，使用它的正向蕴含。"
  Hint (hidden := true) "`exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp h y`。"
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp h y

Conclusion "在等维的有限向量空间之间，线性单射必然满射。因此唯一辨识输入也意味着可以覆盖全部输出。"

/-- 有限等维空间之间的线性映射单射当且仅当满射。 -/
TheoremDoc LinearMap.injective_iff_surjective_of_finrank_eq_finrank as "LinearMap.injective_iff_surjective_of_finrank_eq_finrank" in "维数与投影"
NewTheorem LinearMap.injective_iff_surjective_of_finrank_eq_finrank
