import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 7
Title "两条余数约束的必要条件"
Introduction "两座周期分别为 m、n 的钟报告了余数 a、b。档案员声称这两份记录来自同一个时刻 x，想检查它们是否彼此矛盾。\n\n最大公约数同时整除 m 与 n。先将两个同余式降到这个共同模数，再用 x 将 a 和 b 联系起来。"

Statement (m n a b x : ℕ) (hx : x ≡ a [MOD m]) (hy : x ≡ b [MOD n]) : a ≡ b [MOD m.gcd n] := by
  Hint "分别用 `Nat.gcd_dvd_left`、`Nat.gcd_dvd_right` 降低两个模数。"
  Hint (hidden := true) "降模后的第一条同余是 x 到 a，需要用 `Nat.ModEq.symm` 反转，再用 `Nat.ModEq.trans` 连接第二条。"
  have left := Nat.ModEq.of_dvd (Nat.gcd_dvd_left m n) hx
  have right := Nat.ModEq.of_dvd (Nat.gcd_dvd_right m n) hy
  exact Nat.ModEq.trans (Nat.ModEq.symm left) right

Conclusion "公共解存在时，两个余数必须在最大公约数模下同余。这是一般中国剩余定理中的相容条件。"

/-- 交换同余式的两个代表元。 -/
TheoremDoc Nat.ModEq.symm as "Nat.ModEq.symm" in "同余与模幂"
/-- 通过一个公共代表元连接两条同模数的同余式。 -/
TheoremDoc Nat.ModEq.trans as "Nat.ModEq.trans" in "同余与模幂"
NewTheorem Nat.ModEq.symm Nat.ModEq.trans
