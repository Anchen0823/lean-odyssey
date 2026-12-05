import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 8
Title "挑战：在平面预算中逐步消元"
Introduction "寻找同时满足成本和误差边界的实数坐标。将存在解的条件精确写成仅含参数的不等式。\n\n原条件里要寻找坐标，最终条件只含参数。等价式两个方向分别吃进哪种证据？ 需要回看相关练习时，可打开[同时容忍的最大误差](../intervalfeasibility/7)。"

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

Conclusion "选取见证后可直接验算每条原约束，从而保障消元过程的充分性。"
