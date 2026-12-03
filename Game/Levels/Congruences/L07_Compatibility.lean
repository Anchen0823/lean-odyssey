import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 7
Title "两条余数约束的必要条件"
Introduction "把两个条件分别投影到共同模数，并用同一个 x 连接 a 和 b。"

Statement (m n a b x : ℕ) (hx : x ≡ a [MOD m]) (hy : x ≡ b [MOD n]) : a ≡ b [MOD m.gcd n] := by
  Hint "最大公约数同时整除 m 和 n。先把两个同余式换成同一模数。"
  Hint (hidden := true) "第一条降模后的等式需要 symm，才能从 a 经由 x 到达 b。"
  have left := Nat.ModEq.of_dvd (Nat.gcd_dvd_left m n) hx
  have right := Nat.ModEq.of_dvd (Nat.gcd_dvd_right m n) hy
  exact Nat.ModEq.trans (Nat.ModEq.symm left) right

Conclusion "公共解存在时，两个余数必然在公共因子处一致。"

/-- 交换同余式的两个代表元。 -/
TheoremDoc Nat.ModEq.symm as "Nat.ModEq.symm" in "同余与模幂"
/-- 通过一个公共代表元连接两条同模数的同余式。 -/
TheoremDoc Nat.ModEq.trans as "Nat.ModEq.trans" in "同余与模幂"
NewTheorem Nat.ModEq.symm Nat.ModEq.trans
