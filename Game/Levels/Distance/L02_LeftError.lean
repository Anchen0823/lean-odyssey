import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 2
Title "从中心向左量距离"
Introduction "船移到了参考点左侧，已知 `x ≤ c`。此时 x - c 可能是负数，但距离不能为负。\n\n`abs_of_nonpos` 可以把非正数的绝对值改写成它的相反数。先从 h 推出 x - c ≤ 0，再处理改写后的等式。"

Statement (x c : ℝ) (h : x ≤ c) : |x - c| = c - x := by
  Hint "差 x - c 非正。`sub_nonpos.mpr h` 恰好提供这个符号条件。"
  Hint (hidden := true) "输入 `rw [abs_of_nonpos (sub_nonpos.mpr h)]`，再用 `ring` 验证 -(x - c) = c - x。"
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

Conclusion "两点距离始终非负。带符号的差需要根据方向选择写法，绝对值则把这两种情形统一起来。"

/-- 当 t 非正时，把 |t| 改写成 -t。 -/
TheoremDoc abs_of_nonpos as "abs_of_nonpos" in "绝对值与距离"
NewTheorem abs_of_nonpos
