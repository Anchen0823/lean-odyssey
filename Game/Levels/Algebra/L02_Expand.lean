import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 2
Title "平方差了多少"
Introduction "把二次式整理成完全平方。\n\n若等式两边都是多项式，可在输入框单独写 `ring`。Lean 会展开乘法、合并同类项，并核对两边是否相同。\n\n相关练习：[读懂平方非负](../algebra/1)。"

Statement (a b : ℝ) : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by
  Hint "ring 可以比较等式两侧的多项式系数。输入 `ring`。"
  Hint (hidden := true) "无需为 a 或 b 指定数值，等式对所有系数成立。"
  ring

Conclusion "这个恒等式把代数整理与下一关的序关系连接起来。"

NewTactic ring
