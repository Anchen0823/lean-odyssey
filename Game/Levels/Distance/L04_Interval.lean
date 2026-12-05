import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 4
Title "把误差区间移到中心"
Introduction "航图的中心标记为 c，允许误差为 r。调度员想把距离要求 `|x - c| ≤ r` 换成关于实际位置 x 的左右边界。\n\n先用 `abs_le` 拆出关于 x - c 的不等式，再在两个方向分别移项。注意题面没有另加 r 非负的假设；等价式在任意实数 r 下都成立。"

Statement (x c r : ℝ) : |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  Hint "先用 `rw [abs_le]` 去掉绝对值，看看等价式的两边分别是什么合取。"
  Hint (hidden := true) "每个方向引入 h，再用 `⟨by linarith [h.1], by linarith [h.2]⟩` 分别证明两个界。"
  rw [abs_le]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

Conclusion "以 c 为中心的距离界可以写成区间条件 c - r ≤ x ≤ c + r。分析中的 ε 邻域，以及区间可行性问题，都需要这种转换。"
