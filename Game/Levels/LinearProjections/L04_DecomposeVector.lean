import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 4
Title "每个向量可拆成可见和不可见部分"
Introduction "导航塔准备将每个输入的记录分成两份：可见部分单独保存，不可见部分另行保留，以便最终恢复完整向量。\n\n目标要求交出 a、b，分别属于投影的像与核，并证明 a+b=v。前面已经找到一对自然的候选：观测值本身和剩余向量。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃ a b : V, a∈LinearMap.range p ∧ b∈LinearMap.ker p ∧ a+b=v := by
  Hint "取 a=p v，b=v-p v。像的见证可用 v 自身，核的证据用 `OdysseyProj.hidden p idem v`。"
  Hint (hidden := true) "用 `refine ⟨p v,v-p v,⟨v,rfl⟩,OdysseyProj.hidden p idem v,?_⟩` 后，使用 `abel` 整理加法群等式。"
  refine ⟨p v,v-p v,⟨v,rfl⟩,OdysseyProj.hidden p idem v,?_⟩
  abel

Conclusion "任意输入都可以写成 p v 与 v−p v 的和。两部分分别属于像与核，因而构成一个具体的直和分解。"

/-- 用交换群的加法定律整理等式两端的线性组合。 -/
TacticDoc abel
NewTactic abel
