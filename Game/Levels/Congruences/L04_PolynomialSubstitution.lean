import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 4
Title "在多项式里替换代表元"
Introduction "分别处理平方、常数倍、加法三个组成部分，证明替换代表元后多项式值同余。\n\n相关练习：[换成较小的因数模数](../congruences/3)。"

Statement (m a b : ℕ) (h : a ≡ b [MOD m]) : a ^ 2 + 2 * a + 1 ≡ b ^ 2 + 2 * b + 1 [MOD m] := by
  Hint "把 h 传过每一个运算符，最后给两侧加上同一个 1。"
  Hint (hidden := true) "h.pow 2 处理平方，h.mul_left 2 处理线性项，再用 add 和 add_right。 输入 `exact ((h.pow 2).add (h.mul_left 2)).add_right 1`。"
  exact ((h.pow 2).add (h.mul_left 2)).add_right 1

Conclusion "用相同的运算构造两个表达式，可以逐层传递同余。"

/-- 对同余式两边取相同的自然数次幂。 -/
TheoremDoc Nat.ModEq.pow as "Nat.ModEq.pow" in "同余与模幂"
/-- 将同一模数的两条同余式逐项相加。 -/
TheoremDoc Nat.ModEq.add as "Nat.ModEq.add" in "同余与模幂"
/-- 同时在等式两侧的左边乘上一个系数，保持同余。 -/
TheoremDoc Nat.ModEq.mul_left as "Nat.ModEq.mul_left" in "同余与模幂"
/-- 对两个同余的代表元加上同一个自然数。 -/
TheoremDoc Nat.ModEq.add_right as "Nat.ModEq.add_right" in "同余与模幂"
NewTheorem Nat.ModEq.pow Nat.ModEq.add Nat.ModEq.mul_left Nat.ModEq.add_right
