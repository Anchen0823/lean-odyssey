import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 4
Title "由后一对恢复前项"
Introduction "证明自然数的截断减法在本递推中能准确恢复前一项。\n\n相关练习：[从正增量得到严格增长](../fibonacci/3)。"

Statement (n : ℕ) : Nat.fib (n+2) - Nat.fib (n+1) = Nat.fib n := by
  Hint "把被减数展开为两个非负数之和。输入 `rw [Nat.fib_add_two]`。"
  Hint (hidden := true) "先 rw [Nat.fib_add_two]。"
  rw [Nat.fib_add_two]
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "这一步把正向递推转成了精确的反向步骤。"

/-- 两个相邻项的差可恢复其前一项。 -/
TheoremDoc Nat.fib_add_two_sub_fib_add_one as "Nat.fib_add_two_sub_fib_add_one" in "斐波那契"
NewTheorem Nat.fib_add_two_sub_fib_add_one
