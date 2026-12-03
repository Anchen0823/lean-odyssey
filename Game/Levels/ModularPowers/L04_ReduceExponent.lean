import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 4
Title "按余数拆分指数"
Introduction "把任意指数分解为若干整周期和一个剩余指数。\n\n相关练习：[将指数平移一个周期](../modularpowers/3)。"

Statement (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^r ≡ a^(r%k) [MOD n] := by
  Hint "Nat.mod_add_div 给出余数加整周期的等式。输入 `have many : a^(k*(r/k)) ≡ 1 [MOD n] := by rw [pow_mul]; simpa using h.pow (r/k)`。"
  Hint (hidden := true) "令 q = r/k，把整周期幂与余数幂相乘。"
  have many : a^(k*(r/k)) ≡ 1 [MOD n] := by
    rw [pow_mul]
    simpa using h.pow (r/k)
  Hint (strict := true) "沿等式链引入中间量。每一行右端是下一行左端，行末给出这一步成立的理由。"
  Hint (strict := true) (hidden := true) "这段等式链使用多行。在代码编辑模式中保留换行和缩进，输入：\n\n```lean\ncalc\n  a^r = a^(r%k + k*(r/k)) := congrArg (fun j => a^j) (Eq.symm (Nat.mod_add_div r k))\n  _ ≡ a^(r%k) [MOD n] := by\n    rw [pow_add]\n    simpa using (Nat.ModEq.refl (a^(r%k))).mul {many}\n```"
  calc
    a^r = a^(r%k + k*(r/k)) := congrArg (fun j => a^j) (Eq.symm (Nat.mod_add_div r k))
    _ ≡ a^(r%k) [MOD n] := by
      rw [pow_add]
      simpa using (Nat.ModEq.refl (a^(r%k))).mul many

Conclusion "有了一个周期，就能把大指数化小。"

/-- Reduce the exponent modulo a known period for this base and modulus. -/
theorem OdysseyPower.reduce (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^r ≡ a^(r%k) [MOD n] :=
  MyGame.ModularPowers.level4 a n k r h

/-- 按一个已知周期缩小指数，底数与模数保持原值。 -/
TheoremDoc OdysseyPower.reduce as "OdysseyPower.reduce" in "同余与模幂"

/-- 余数加上除数与商的乘积等于原数。 -/
TheoremDoc Nat.mod_add_div as "Nat.mod_add_div" in "同余与模幂"

/-- 自然数与自身同余。 -/
TheoremDoc Nat.ModEq.refl as "Nat.ModEq.refl" in "同余与模幂"

/-- 逐项相乘两个同余式。 -/
TheoremDoc Nat.ModEq.mul as "Nat.ModEq.mul" in "同余与模幂"
NewTheorem OdysseyPower.reduce Nat.mod_add_div Nat.ModEq.refl Nat.ModEq.mul
