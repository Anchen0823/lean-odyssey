import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 2
Title "把递推写成一对状态"
Introduction "修理师不想保存计数器的完整历史，只保留相邻两项。每次更新时，旧的第二项成为新状态的第一项，两个旧值之和成为新的第二项。\n\n本关用有序对描述更新规则。`Nat.fib_add_two` 是斐波那契递推公式。"

Statement (n : ℕ) : (Nat.fib (n+1), Nat.fib (n+2)) = (Nat.fib (n+1), Nat.fib n + Nat.fib (n+1)) := by
  Hint "两个有序对的第一坐标已经相同，第二坐标需要展开递推。"
  Hint (hidden := true) "用 `rw [Nat.fib_add_two]`。"
  rw [Nat.fib_add_two]

Conclusion "相邻两项构成足够的状态信息，可以决定所有后续项。这种状态表示也常用于实现迭代算法。"

/-- 用前两个相邻项表达下标 n+2 的项。 -/
TheoremDoc Nat.fib_add_two as "Nat.fib_add_two" in "斐波那契"
NewTheorem Nat.fib_add_two
