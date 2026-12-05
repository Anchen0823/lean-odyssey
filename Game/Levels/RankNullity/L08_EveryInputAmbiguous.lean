import Game.Levels.RankNullity.L07_InvisibleVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 8
Title "挑战：每个输入都有不可区分的伙伴"
Introduction "调度员发现装置存在不可见方向，希望进一步确定信息丢失究竟只影响某几个特殊输入，还是每个输入都会受到影响。\n\n这是独立挑战。对题面任意给定的 x，请构造一个不同于 x、却产生相同输出的 z。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) (x : V) : ∃ z : V, z ≠ x ∧ f z=f x := by
  obtain ⟨v,nz,hv⟩ := OdysseyRank.invisible f h
  refine ⟨x+v,?_,?_⟩
  · intro eqn
    apply nz
    exact add_left_cancel (Eq.trans eqn (Eq.symm (add_zero x)))
  · rw [map_add,hv,add_zero]

Conclusion "取非零核向量 v 并令 z=x+v，即可为每个输入构造一个不可区分的伙伴。核揭示的是整个空间中的系统性歧义。"

/-- 降维的线性映射在每个输入处都有不可区分的另一输入。 -/
theorem OdysseyRank.ambiguous {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) (x : V) : ∃ z : V, z ≠ x ∧ f z=f x :=
  MyGame.RankNullity.level8 f h x

/-- 降维的线性映射在每个输入处都有不可区分的另一输入。 -/
TheoremDoc OdysseyRank.ambiguous as "OdysseyRank.ambiguous" in "维数与投影"

/-- 加法等式两边相同的左加数可同时消去。 -/
TheoremDoc add_left_cancel as "add_left_cancel" in "维数与投影"
NewTheorem OdysseyRank.ambiguous add_left_cancel
