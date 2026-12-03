import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 4
Title "每个向量可拆成可见和不可见部分"
Introduction "构造属于像的向量和属于核的向量，并验证两者之和还原输入。\n\n`abel` 会按交换群的加法规则整理等式两侧。例如交换加数、更改括号或消去相反数都可以交给它。\n\n相关练习：[像与核只能交于零](../linearprojections/3)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃ a b : V, a∈LinearMap.range p ∧ b∈LinearMap.ker p ∧ a+b=v := by
  Hint "取观测本身作为第一项。输入 `refine ⟨p v,v-p v,⟨v,rfl⟩,OdysseyProj.hidden p idem v,?_⟩`。"
  Hint (hidden := true) "第二项应当抵消从原向量取走的分量。"
  refine ⟨p v,v-p v,⟨v,rfl⟩,OdysseyProj.hidden p idem v,?_⟩
  Hint (strict := true) "用交换群运算整理并比较两边的项。"
  Hint (strict := true) (hidden := true) "输入 `abel`。"
  abel

Conclusion "得到了每个输入的具体直和分解。"

/-- 用交换群的加法定律整理等式两端的线性组合。 -/
TacticDoc abel
NewTactic abel
