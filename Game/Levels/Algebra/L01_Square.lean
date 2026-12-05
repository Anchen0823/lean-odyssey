import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 1
Title "读懂平方非负"
Introduction "将库定理 sq_nonneg 用于一个完整的表达式。\n\n定理也能像函数一样接收参数。`sq_nonneg t` 给出 `0 ≤ t ^ 2`；若底数是整个和式，就写 `sq_nonneg (x + y)`。括号使 Lean 把整个式子当作一个参数。 [写法速查](/odyssey-review/syntax.html#application)\n\n相关练习：[把假设交还给目标](../logic/1)。"

Statement (x : ℝ) : 0 ≤ (x - 1) ^ 2 := by
  Hint "检查 sq_nonneg 的参数。平方底数可以包含减法。"
  Hint (hidden := true) "给 sq_nonneg 的唯一参数应是 x - 1。 输入 `exact sq_nonneg (x - 1)`。"
  exact sq_nonneg (x - 1)

Conclusion "定理可以作用于任意实数表达式。"

NewTheorem sq_nonneg
