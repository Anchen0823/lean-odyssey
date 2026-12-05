import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 6
Title "互补观测自身也是投影"
Introduction "绘图师将剩余向量的提取操作单独封装成线性映射 `LinearMap.id-p`。他希望确认提取不可见部分本身也是一种投影。\n\n第一次应用互补映射得到 v−p v，它已经属于原投影的核。第二次提取时，原投影不会再删去任何非零部分。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : (LinearMap.id-p : V →ₗ[K] V) ((LinearMap.id-p : V →ₗ[K] V) v)=(LinearMap.id-p : V →ₗ[K] V) v := by
  Hint "用 `change (v-p v)-p (v-p v)=v-p v` 展开两次应用。"
  Hint (hidden := true) "`rw [map_sub,idem,sub_self,sub_zero]`，将原投影作用在剩余量上的结果消成零。"
  change (v-p v)-p (v-p v)=v-p v
  rw [map_sub,idem,sub_self,sub_zero]

Conclusion "互补投影同样具有幂等性。原投影保留可见方向，互补投影保留剩余方向，两者共同组成恒等映射。"
