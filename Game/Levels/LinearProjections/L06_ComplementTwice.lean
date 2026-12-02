import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 6
Title "互补观测自身也是投影"
Introduction "把原向量减去观测值定义为另一个线性映射，证明该映射幂等。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : (LinearMap.id-p : V →ₗ[K] V) ((LinearMap.id-p : V →ₗ[K] V) v)=(LinearMap.id-p : V →ₗ[K] V) v := by
  Hint "把线性映射相减展开成逐点相减。"
  Hint (hidden := true) "第一次保留的向量已经落入原投影的核。"
  change (v-p v)-p (v-p v)=v-p v
  rw [map_sub,idem,sub_self,sub_zero]

Conclusion "取不可见部分同样定义了一个投影。"
