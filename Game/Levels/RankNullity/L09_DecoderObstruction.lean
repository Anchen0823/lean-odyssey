import Game.Levels.RankNullity.L08_EveryInputAmbiguous
import Game.Levels.RankNullity.L07_InvisibleVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

World "RankNullity"
Level 9
Title "挑战：排除任意无损解码器"
Introduction "高塔的最后一项验收允许工程师使用任意解码算法 `decode : W → V`，甚至不要求它是线性的。唯一要求是它能恢复所有输入。\n\n`Function.LeftInverse decode f` 表示对每个 x 都有 decode(f x)=x。这是独立综合挑战，请证明在题面的严格降维条件下这样的解码器不可能存在。"

Statement {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ¬ ∃ decode : W → V, Function.LeftInverse decode f := by
  rintro ⟨decode,left⟩
  obtain ⟨v,nz,hv⟩ := OdysseyRank.invisible f h
  apply nz
  apply left.injective
  rw [hv,map_zero]

Conclusion "任何左逆都会迫使原映射是单射；严格降维的线性映射却具有非零核向量。因此即使解码器是任意函数，也无法从相同的输出恢复两个不同输入。"

/-- 若可以从输出恢复每个输入，原映射一定单射。 -/
TheoremDoc Function.LeftInverse.injective as "Function.LeftInverse.injective" in "维数与投影"

/-- 加法同态或线性映射把零向量送到零。 -/
TheoremDoc map_zero as "map_zero" in "维数与投影"
NewTheorem Function.LeftInverse.injective map_zero
