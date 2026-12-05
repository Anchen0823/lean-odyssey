import Game.Levels.LinearProjections.L05_RecoverVisible
import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 9
Title "挑战：像和核唯一确定观测算子"
Introduction "航图修复进入最后的综合验收。高塔保存着两个幂等线性观测 p、q 的记录，它们拥有完全相同的像与核。绘图师希望确认：只凭这两个子空间，能否确定实际的观测算子？\n\n这是独立挑战。请证明 p=q；题面没有规定它们的坐标公式，也没有假设投影是正交投影。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (q : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (idemQ : ∀ v, q (q v)=q v) (image : LinearMap.range p=LinearMap.range q) (kernel : LinearMap.ker p=LinearMap.ker q) : p=q := by
  ext v
  have visible : p v∈LinearMap.range q := image ▸ ⟨v,rfl⟩
  have inKernel : v-p v∈LinearMap.ker q := kernel ▸ OdysseyProj.hidden p idem v
  symm
  exact OdysseyProj.visible q idemQ v (p v) (v-p v) visible inKernel (by abel)

Conclusion "两个投影共享同一组可见方向与不可见方向，因而对任意输入都必须选取相同的唯一分解，得到相同的可见部分。像与互补核共同确定投影，只给出像却不足以确定投影方向。\n\n高塔的观测记录已经核验。从港口的第一份逻辑证据，到这里的唯一分解，你所使用的始终是同一种方法：明确目标、寻找足够的依据，再让 Lean 检查每一步。无论是否已经探索其他航线，都可以带着这套方法继续走向新的数学问题。"
