import Game.Levels.LinearProjections.L05_RecoverVisible
import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 9
Title "挑战：像和核唯一确定观测算子"
Introduction "两个幂等线性观测有完全相同的像和核。证明从这些子空间信息就能确定两个线性映射相等。\n\n两个观测对像和核给出相同信息；目标却是它们在任意输入上的作用一致。 需要回看相关练习时，可打开[互补投影的像恰好是原来的核](../linearprojections/7)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (q : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (idemQ : ∀ v, q (q v)=q v) (image : LinearMap.range p=LinearMap.range q) (kernel : LinearMap.ker p=LinearMap.ker q) : p=q := by
  ext v
  have visible : p v∈LinearMap.range q := image ▸ ⟨v,rfl⟩
  have inKernel : v-p v∈LinearMap.ker q := kernel ▸ OdysseyProj.hidden p idem v
  symm
  exact OdysseyProj.visible q idemQ v (p v) (v-p v) visible inKernel (by abel)

Conclusion "固定像与互补核同时确定投影。仅给像不足以指定沿哪个方向投影。"
