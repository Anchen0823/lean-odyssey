import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 7
Title "互补投影的像恰好是原来的核"
Introduction "建立双向包含，证明互补映射可以且只可以表示那些被原观测消去的向量。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) : LinearMap.range (LinearMap.id-p)=LinearMap.ker p := by
  Hint "从互补投影的值出发可以直接验证核条件。"
  Hint (hidden := true) "反向对核成员取自身为原像。"
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact OdysseyProj.hidden p idem v
  · intro hx
    refine ⟨x,?_⟩
    change x-p x=x
    change p x=0 at hx
    rw [hx,sub_zero]

Conclusion "交换投影视角时，不可见向量成为完整的像。"
