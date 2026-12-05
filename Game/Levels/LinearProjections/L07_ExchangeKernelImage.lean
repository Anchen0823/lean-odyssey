import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 7
Title "互补投影的像恰好是原来的核"
Introduction "现在有两台互补的观测设备，绘图师希望精确确认第二台设备能够输出的向量集合。\n\n要证明互补投影的像等于原投影的核，需要验证双向成员关系：互补投影的每个输出都不可见；而任意不可见向量都可以作为互补投影的输出。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) : LinearMap.range (LinearMap.id-p)=LinearMap.ker p := by
  Hint "用 `ext x` 和 `constructor`。正向取出互补投影的原像 v，使用 `OdysseyProj.hidden p idem v`。"
  Hint (hidden := true) "反向选择 x 自身作为原像，将 hx 改成 `p x=0`，剩余等式 `x-p x=x` 可由 `rw [hx,sub_zero]` 完成。"
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact OdysseyProj.hidden p idem v
  · intro hx
    refine ⟨x,?_⟩
    change x-p x=x
    change p x=0 at hx
    rw [hx,sub_zero]

Conclusion "互补投影的像恰好是原投影的核。因此切换观测视角后，原先不可见的方向变成了完整的可见空间。"
