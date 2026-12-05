import Game.Levels.LinearProjections.L01_FixImage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 3
Title "像与核只能交于零"
Introduction "档案员发现一个向量 x 同时出现在投影的像与核中。他希望核验这两类信息究竟能有多少重叠。\n\n像成员保证 p x=x，核成员保证 p x=0。两份性质的左侧都是 p x，因此能够连接成关于 x 的等式。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hr : x∈LinearMap.range p) (hk : x∈LinearMap.ker p) : x=0 := by
  Hint "用 `OdysseyProj.fixed p idem x hr` 取得像中的固定点等式，再读出 hk 的核条件。"
  Hint (hidden := true) "`exact (OdysseyProj.fixed p idem x hr).symm.trans hk`。"
  exact (OdysseyProj.fixed p idem x hr).symm.trans hk

Conclusion "像与核只有零向量这一共同元素。这说明可见部分与不可见部分没有非零的重叠，为分解的唯一性提供了依据。"
