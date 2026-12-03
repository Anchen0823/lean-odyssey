import Game.Levels.LinearProjections.L01_FixImage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 3
Title "像与核只能交于零"
Introduction "一个向量既能由观测产生，又被观测消去，证明它为零。\n\n相关练习：[原向量与观测之差不可见](../linearprojections/2)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hr : x∈LinearMap.range p) (hk : x∈LinearMap.ker p) : x=0 := by
  Hint "分别写出像中不动、核中映零。"
  Hint (hidden := true) "两个结论的左端相同。 输入 `exact (OdysseyProj.fixed p idem x hr).symm.trans hk`。"
  exact (OdysseyProj.fixed p idem x hr).symm.trans hk

Conclusion "两个分量的交集只含零向量。"
