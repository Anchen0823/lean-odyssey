import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 4
Title "在多项式里替换代表元"
Introduction "计时装置要计算一条多项式公式，但原始时刻只以余数类的形式保存。工程师想确认，换用同余的代表元不会改变公式结果的余数。\n\n将 a² + 2a + 1 按表达式结构分开：平方、常数倍、两次加法。每一步都使用相应的同余保持性质。"

Statement (m a b : ℕ) (h : a ≡ b [MOD m]) : a ^ 2 + 2 * a + 1 ≡ b ^ 2 + 2 * b + 1 [MOD m] := by
  Hint "分别从 h 得到平方项和线性项的同余，再将它们相加。"
  Hint (hidden := true) "`h.pow 2` 与 `h.mul_left 2` 给出两项；用 `.add` 合并，再用 `.add_right 1` 添加常数。"
  exact ((h.pow 2).add (h.mul_left 2)).add_right 1

Conclusion "同余对加法、乘法和自然数次幂相容。因此许多计算只需操作余数类，不必恢复原来的数值。"

/-- 对同余式两边取相同的自然数次幂。 -/
TheoremDoc Nat.ModEq.pow as "Nat.ModEq.pow" in "同余与模幂"
/-- 将同一模数的两条同余式逐项相加。 -/
TheoremDoc Nat.ModEq.add as "Nat.ModEq.add" in "同余与模幂"
/-- 同时在等式两侧的左边乘上一个系数，保持同余。 -/
TheoremDoc Nat.ModEq.mul_left as "Nat.ModEq.mul_left" in "同余与模幂"
/-- 对两个同余的代表元加上同一个自然数。 -/
TheoremDoc Nat.ModEq.add_right as "Nat.ModEq.add_right" in "同余与模幂"
NewTheorem Nat.ModEq.pow Nat.ModEq.add Nat.ModEq.mul_left Nat.ModEq.add_right
