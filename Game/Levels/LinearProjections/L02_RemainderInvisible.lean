import Game.Metadata
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 2
Title "原向量与观测之差不可见"
Introduction "绘图师知道原向量 v 及其投影 p v，希望将未被保留的信息单独记录下来。\n\n定义剩余向量为 v−p v。要证明它属于核，只需验证 p(v−p v)=0。利用线性映射的减法保持性和投影幂等性。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : v-p v∈LinearMap.ker p := by
  Hint "用 `change p (v-p v)=0` 将核成员目标写成等式。"
  Hint (hidden := true) "`rw [map_sub,idem,sub_self]`。"
  change p (v-p v)=0
  rw [map_sub,idem,sub_self]

Conclusion "原向量减去可见部分后，剩余向量完全不可见。它属于核，而不是像中的另一份观测值。"

/-- 任意向量与其投影的差落在投影的核内。 -/
theorem OdysseyProj.hidden {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : v-p v∈LinearMap.ker p :=
  MyGame.LinearProjections.level2 p idem v

/-- 任意向量与其投影的差落在投影的核内。 -/
TheoremDoc OdysseyProj.hidden as "OdysseyProj.hidden" in "维数与投影"
NewTheorem OdysseyProj.hidden
