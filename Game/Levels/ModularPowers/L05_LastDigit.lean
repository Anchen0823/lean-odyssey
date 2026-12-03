import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 5
Title "三的幂的末位"
Introduction "给出所有指数形如 4q+2 的三的幂的十进制末位。\n\n相关练习：[按余数拆分指数](../modularpowers/4)。"

Statement (q : ℕ) : 3^(4*q+2) ≡ 9 [MOD 10] := by
  Hint "先算出 3 的四次幂的末位。输入 `have cycle : (3:ℕ)^4 ≡ 1 [MOD 10] := by decide`。"
  Hint (hidden := true) "把余下的二次幂单独乘在右边。"
  have cycle : (3:ℕ)^4 ≡ 1 [MOD 10] := by decide
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [pow_add, pow_mul]`。"
  rw [pow_add, pow_mul]
  Hint (strict := true) "Lean 会化简现有证据和目标，再比较两者；using 后放提供证据的那一项。输入 `simpa using ({cycle}.pow q).mul_right 9`。"
  simpa using (cycle.pow q).mul_right 9

Conclusion "一次小指数计算确定整个无穷子序列的末位。"

/-- 同余式两边可以同乘一个右因子。 -/
TheoremDoc Nat.ModEq.mul_right as "Nat.ModEq.mul_right" in "同余与模幂"
NewTheorem Nat.ModEq.mul_right
