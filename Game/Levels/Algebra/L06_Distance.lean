import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 6
Title "变化题：偏离中点的代价"
Introduction "临行前，测量师递来一张以任意参考值 m 为标准的公式。外形不同，但背后仍是一个偏差平方。\n\n试着自己将目标整理成「某个平方非负」。先想数学关系，再选策略。"

Statement (x m : ℝ) : 2 * x * m - m ^ 2 ≤ x ^ 2 := by
  Hint "把目标右侧减去左侧，看看能组成哪一个平方。"
  Hint (hidden := true) "`sq_nonneg (x - m)` 提供关键事实，可配合 `nlinarith` 完成证明。"
  nlinarith [sq_nonneg (x - m)]

Conclusion "仪器校准完成。你已能从不同形式的不等式中识别同一个非负平方。距离与误差、证明工坊都将继续用到这一技巧。"
