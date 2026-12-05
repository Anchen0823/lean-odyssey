import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 2
Title "平方差了多少"
Introduction "测量师拿出同一条误差公式的两种写法：一种将各项展开，另一种直接写成差的平方。你要证明它们始终相同，而不只是验证某一组读数。\n\n`ring` 会整理多项式，判断两边是否相等。"

Statement (a b : ℝ) : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by
  Hint "两边都是多项式。可以用 `ring` 整理它们并比较结果。"
  Hint (hidden := true) "直接输入 `ring`，不必给 a 或 b 代入具体数值。"
  ring

Conclusion "两种计算式完全一致。你找到了 `a² + b² - 2ab` 与 `(a - b)²` 之间的关系，下一关将用它推出不等式。"

NewTactic ring
