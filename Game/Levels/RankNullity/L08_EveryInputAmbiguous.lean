import Game.Levels.RankNullity.L07_InvisibleVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 8
Title "挑战：每个输入都有不可区分的伙伴"
Introduction "对任意指定输入，构造另一输入，使两个输入具有完全相同的观测值。\n\n第二个输入要和给定输入不同，同时产生完全相同的输出。 需要回看相关练习时，可打开[压缩产生不可见方向](../ranknullity/7)。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) (x : V) : ∃ z : V, z ≠ x ∧ f z=f x := by
  obtain ⟨v,nz,hv⟩ := OdysseyRank.invisible f h
  refine ⟨x+v,?_,?_⟩
  · intro eqn
    apply nz
    exact add_left_cancel (Eq.trans eqn (Eq.symm (add_zero x)))
  · rw [map_add,hv,add_zero]

Conclusion "用非零核向量平移每个输入，能系统构造所有输入端的歧义。"

/-- 降维的线性映射在每个输入处都有不可区分的另一输入。 -/
theorem OdysseyRank.ambiguous {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) (x : V) : ∃ z : V, z ≠ x ∧ f z=f x :=
  MyGame.RankNullity.level8 f h x

/-- 降维的线性映射在每个输入处都有不可区分的另一输入。 -/
TheoremDoc OdysseyRank.ambiguous as "OdysseyRank.ambiguous" in "维数与投影"

/-- 加法等式两边相同的左加数可同时消去。 -/
TheoremDoc add_left_cancel as "add_left_cancel" in "维数与投影"
NewTheorem OdysseyRank.ambiguous add_left_cancel
