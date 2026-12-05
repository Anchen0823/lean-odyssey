import Game.Levels.LinearProjections.L05_RecoverVisible
import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 8
Title "挑战：分解作为有序对唯一"
Introduction "档案员准备恢复最后一批观测记录。他需要确认每个向量的可见与不可见分量不仅存在，而且作为一对向量是唯一确定的。\n\n这是独立综合挑战。请证明题面的唯一存在命题：有序对 z 的第一项属于像、第二项属于核，两项之和为给定输入 v。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃! z : V × V, z.1∈LinearMap.range p ∧ z.2∈LinearMap.ker p ∧ z.1+z.2=v := by
  refine ⟨(p v,v-p v),⟨⟨v,rfl⟩,OdysseyProj.hidden p idem v,by dsimp; abel⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,e⟩
  have recover := OdysseyProj.visible p idem v a b ha hb e
  apply Prod.ext
  · exact recover.symm
  · change b=v-p v
    rw [recover,← e]; abel

Conclusion "可见部分必为 p v，剩余部分只能是 v−p v。唯一分解使两份记录能够分别保存，并保证在两份都完整时恢复原向量。"

/-- 展开可由定义计算的投影、函数或局部定义。 -/
TacticDoc dsimp
NewTactic dsimp
