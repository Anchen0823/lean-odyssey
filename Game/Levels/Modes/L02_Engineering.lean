import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

World "Modes"
Level 2
Title "工程练习 · 给自动化一个引理"
Introduction "同一个 A03 命题，改用工程路线。选择 Mathlib 中最有信息量的非负事实，再让 nlinarith 处理展开和移项。\n\n相关练习：[从平方读出不等式](../algebra/3)。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "自动化需要知道哪一个平方非负。输入 `nlinarith [sq_nonneg (b - a)]`。"
  Hint (hidden := true) "把 sq_nonneg (b - a) 作为 nlinarith 的额外输入。"
  nlinarith [sq_nonneg (b - a)]

Conclusion "选择关键引理仍是这段短证明中最重要的数学步骤。"
