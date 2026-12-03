import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 2
Title "同时满足两个上界"
Introduction "用一个上端点刻画 x 同时小于两个给定实数的严格约束。\n\n相关练习：[合并两个下界](../intervalfeasibility/1)。"

Statement (x u v : ℝ) : (x<u ∧ x<v) ↔ x<min u v := by
  Hint "在两个严格上界中取较小者。输入 `exact lt_min_iff.symm`。"
  Hint (hidden := true) "沿着 min 的两个上界可以恢复各自的不等式。"
  exact lt_min_iff.symm

Conclusion "开端点的严格性在合并后也要保留。"

/-- 小于最小值等价于分别严格小于两个输入。 -/
TheoremDoc lt_min_iff as "lt_min_iff" in "序与不等式"
NewTheorem lt_min_iff
