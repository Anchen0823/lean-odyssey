import Game.Levels.LinearProjections.L05_RecoverVisible
import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 8
Title "挑战：分解作为有序对唯一"
Introduction "对任意向量，证明满足像和核条件的分解有且仅有一组。\n\n`dsimp` 只做按定义可以进行的计算，例如把 `(x, y).1` 读成 x。可用它先去掉配对和投影，再看余下要证明什么。\n\n要求的是带两个子空间条件的分解，存在这样的向量对和这对向量唯一都要证明。 需要回看相关练习时，可打开[互补投影的像恰好是原来的核](../linearprojections/7)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃! z : V × V, z.1∈LinearMap.range p ∧ z.2∈LinearMap.ker p ∧ z.1+z.2=v := by
  refine ⟨(p v,v-p v),⟨⟨v,rfl⟩,OdysseyProj.hidden p idem v,by dsimp; abel⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,e⟩
  have recover := OdysseyProj.visible p idem v a b ha hb e
  apply Prod.ext
  · exact recover.symm
  · change b=v-p v
    rw [recover,← e]; abel

Conclusion "唯一分解让观测值和丢失信息可以分别存储再完整重建。"

/-- 展开可由定义计算的投影、函数或局部定义。 -/
TacticDoc dsimp
NewTactic dsimp
