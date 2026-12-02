import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 4
Title "把误差区间移到中心"
Introduction "将误差界翻译为以 c 为中心的闭区间条件。"

Statement (x c r : ℝ) : |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  Hint "abs_le 给出的是关于 x - c 的两个不等式。"
  Hint (hidden := true) "在两个方向分别取出 h.1 与 h.2，移项即可。"
  rw [abs_le]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

Conclusion "平移保留顺序，中心只改变区间端点的位置。"
