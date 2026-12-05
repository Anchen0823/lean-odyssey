import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 3
Title "把一个误差界拆成两个"
Introduction "测量站只公布误差 e 的绝对值不超过 r。绘图师需要知道有符号的误差究竟落在哪个区间。\n\n`|e| ≤ r` 同时限制了误差向左与向右的大小。它等价于 `-r ≤ e ∧ e ≤ r`。寻找连接这两种写法的定理。"

Statement (e r : ℝ) (h : |e| ≤ r) : -r ≤ e ∧ e ≤ r := by
  Hint "已有 h 是等价关系左边的命题，目标是右边。应选哪个方向？"
  Hint (hidden := true) "`exact abs_le.mp h` 可以直接将 h 转为两个不等式的合取。"
  exact abs_le.mp h

Conclusion "一个绝对值上界对应两条方向相反的线性约束。使用 `.mp` 拆出约束，使用 `.mpr` 则可以从约束重新建立绝对值上界。"

/-- 绝对值上界等价于正反两个不等式。 -/
TheoremDoc abs_le as "abs_le" in "绝对值与距离"
NewTheorem abs_le
