import Game.Levels.LinearProjections.L01_FixImage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 5
Title "从任意合法分解恢复可见部分"
Introduction "若 v=a+b，其中 a 在像中、b 在核内，证明 a 一定等于 p v。\n\n相关练习：[每个向量可拆成可见和不可见部分](../linearprojections/4)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v a b : V) (ha : a∈LinearMap.range p) (hb : b∈LinearMap.ker p) (eqn : a+b=v) : p v=a := by
  Hint "在线性映射下计算分解的和。输入 `change p b=0 at hb`。"
  Hint (hidden := true) "第一项固定，第二项消失。"
  change p b=0 at hb
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← eqn,map_add,OdysseyProj.fixed p idem a ha,hb,add_zero]`。"
  rw [← eqn,map_add,OdysseyProj.fixed p idem a ha,hb,add_zero]

Conclusion "任何合法分解的可见部分都已确定。"

/-- 在任意像与核的分解中可见部分唯一。 -/
theorem OdysseyProj.visible {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v a b : V) (ha : a∈LinearMap.range p) (hb : b∈LinearMap.ker p) (eqn : a+b=v) : p v=a :=
  MyGame.LinearProjections.level5 p idem v a b ha hb eqn

/-- 在任意像与核的分解中可见部分唯一。 -/
TheoremDoc OdysseyProj.visible as "OdysseyProj.visible" in "维数与投影"
NewTheorem OdysseyProj.visible
