import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 6
Title "等维时由唯一解推到存在解"
Introduction "已知输入与输出空间等维且编码单射。为任意指定输出找出一个原像。\n\n相关练习：[从输出容量得到核的下界](../ranknullity/5)。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (eqdim : finrank K V=finrank K W) (h : Function.Injective f) (y : W) : ∃ x, f x=y := by
  Hint "先借助维数条件把单射证据变成满射证据。"
  Hint (hidden := true) "满射可在任何指定 y 处给出原像。 输入 `exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp h y`。"
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp h y

Conclusion "在等维条件下可辨认输入也就足以重建任意输出。"

/-- 有限等维空间之间的线性映射单射当且仅当满射。 -/
TheoremDoc LinearMap.injective_iff_surjective_of_finrank_eq_finrank as "LinearMap.injective_iff_surjective_of_finrank_eq_finrank" in "维数与投影"
NewTheorem LinearMap.injective_iff_surjective_of_finrank_eq_finrank
