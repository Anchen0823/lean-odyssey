import Game.Metadata
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 4
Title "核维数为零保证可辨识"
Introduction "给出核维数为零的证据，证明不同输入不会产生同一输出。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (h : finrank K (ker f)=0) : Function.Injective f := by
  Hint "有限维子空间维数为零当且仅当它是底子空间。"
  Hint (hidden := true) "线性映射单射当且仅当核为底。"
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp h

Conclusion "有限维的零化度可以代替逐点可辨识性测试。"

/-- 在有限维条件下，子空间维数为零当且仅当子空间为底。 -/
TheoremDoc Submodule.finrank_eq_zero as "Submodule.finrank_eq_zero" in "秩与零化度"
NewTheorem Submodule.finrank_eq_zero
