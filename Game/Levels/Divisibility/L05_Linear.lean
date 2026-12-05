import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 5
Title "所有整数线性组合"
Introduction "允许对两个倍数分别加权，再把结果相加。\n\n相关练习：[从和中减去已知倍数](../divisibility/4)。"

Statement (d a b m n : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ m * a + n * b := by
  Hint "将目标拆成左乘 m 与左乘 n 的两个整除关系。"
  Hint (hidden := true) "dvd_mul_of_dvd_right 会在给定倍数左侧再乘一个整数。 输入 `exact Int.dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)`。"
  exact Int.dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)

Conclusion "权重可以为负，从而同时覆盖加法和减法。"

/-- 整除两个加数即可整除它们的和。 -/
TheoremDoc Int.dvd_add as "Int.dvd_add" in "素因数与整除"
/-- 已知 d ∣ a，可推出 d ∣ m * a。 -/
TheoremDoc dvd_mul_of_dvd_right as "dvd_mul_of_dvd_right" in "素因数与整除"
NewTheorem Int.dvd_add dvd_mul_of_dvd_right
