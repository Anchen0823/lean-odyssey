import Game.Metadata
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 2
Title "原向量与观测之差不可见"
Introduction "证明从向量减去自己的观测以后，剩余部分落入线性观测的核。\n\n相关练习：[像中的向量都是不动点](../linearprojections/1)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : v-p v∈LinearMap.ker p := by
  Hint "核成员条件是被映到零。输入 `change p (v-p v)=0`。"
  Hint (hidden := true) "使用线性映射保持减法。"
  change p (v-p v)=0
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [map_sub,idem,sub_self]`。"
  rw [map_sub,idem,sub_self]

Conclusion "被删除的那一部分在此观测下等于零。"

/-- 任意向量与其投影的差落在投影的核内。 -/
theorem OdysseyProj.hidden {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : v-p v∈LinearMap.ker p :=
  MyGame.LinearProjections.level2 p idem v

/-- 任意向量与其投影的差落在投影的核内。 -/
TheoremDoc OdysseyProj.hidden as "OdysseyProj.hidden" in "维数与投影"
NewTheorem OdysseyProj.hidden
