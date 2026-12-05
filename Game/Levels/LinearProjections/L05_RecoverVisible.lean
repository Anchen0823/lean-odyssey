import Game.Levels.LinearProjections.L01_FixImage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 5
Title "从任意合法分解恢复可见部分"
Introduction "另一位工程师没有使用上一关的显式公式，而是交来任意一组符合要求的分解 v=a+b。绘图师要判断它的可见部分是否与原来的观测一致。\n\n对重建等式应用线性映射 p。由于 a 在像中，p a=a；由于 b 在核中，p b=0。两项合并即可恢复可见部分。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v a b : V) (ha : a∈LinearMap.range p) (hb : b∈LinearMap.ker p) (eqn : a+b=v) : p v=a := by
  Hint "将 hb 改写成 `p b=0`，再用 `← eqn` 将目标中的 v 替换为 a+b。"
  Hint (hidden := true) "依次使用 `map_add`、`OdysseyProj.fixed p idem a ha`、hb 与 `add_zero`。"
  change p b=0 at hb
  rw [← eqn,map_add,OdysseyProj.fixed p idem a ha,hb,add_zero]

Conclusion "任何满足像与核条件的分解，其可见部分都等于 p v。这项性质不仅验证一个候选方案，也排除了其他不同的可见部分。"

/-- 在任意像与核的分解中可见部分唯一。 -/
theorem OdysseyProj.visible {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v a b : V) (ha : a∈LinearMap.range p) (hb : b∈LinearMap.ker p) (eqn : a+b=v) : p v=a :=
  MyGame.LinearProjections.level5 p idem v a b ha hb eqn

/-- 在任意像与核的分解中可见部分唯一。 -/
TheoremDoc OdysseyProj.visible as "OdysseyProj.visible" in "维数与投影"
NewTheorem OdysseyProj.visible
