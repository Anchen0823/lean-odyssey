import Game.Levels.RankNullity.L08_EveryInputAmbiguous
import Game.Levels.RankNullity.L07_InvisibleVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 9
Title "挑战：排除任意无损解码器"
Introduction "证明降维的线性编码不可能有恢复每个输入的解码器，允许解码器是任意函数。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ¬ ∃ decode : W → V, Function.LeftInverse decode f := by
  rintro ⟨decode,left⟩
  obtain ⟨v,nz,hv⟩ := OdysseyRank.invisible f h
  apply nz
  apply left.injective
  rw [hv,map_zero]

Conclusion "线性编码若压缩维数，即使允许任意非线性解码器也不能逐个恢复全部输入。"

/-- 若可以从输出恢复每个输入，原映射一定单射。 -/
TheoremDoc Function.LeftInverse.injective as "Function.LeftInverse.injective" in "维数与投影"

/-- 加法同态或线性映射把零向量送到零。 -/
TheoremDoc map_zero as "map_zero" in "维数与投影"
NewTheorem Function.LeftInverse.injective map_zero
