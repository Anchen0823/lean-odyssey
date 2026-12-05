import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 8
Title "挑战：在平面预算中逐步消元"
Introduction "调度员面对一个具有两个实变量的计划，四条线性约束同时限制 x、y 的取值。\n\n这是独立综合挑战。请证明题面给出的两个参数不等式恰好刻画存在可行解的条件，并在反向证明中构造具体的 x、y。"

Statement (a b c d : ℝ) : (∃ x y : ℝ, a≤x ∧ b≤y ∧ x+y≤c ∧ x-y≤d) ↔ a+b≤c ∧ 2*a≤c+d := by
  constructor
  · rintro ⟨x,y,ha,hb,hc,hd⟩
    constructor <;> linarith
  · rintro ⟨budget,shift⟩
    refine ⟨a,max b (a-d),le_rfl,le_max_left _ _,?_,?_⟩
    · have h : max b (a-d) ≤ c-a := max_le (by linarith) (by linarith)
      linarith
    · have h := le_max_right b (a-d)
      linarith

Conclusion "正向消元得到两个必要条件；反向选择 x=a 与适当的最大下界作为 y，逐条验证原约束。只有两方向都成立，消元结果才能作为可靠的可行性判据。"
