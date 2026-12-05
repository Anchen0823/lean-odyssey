import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 5
Title "所有整数线性组合"
Introduction "矿洞的调配表允许对两批已分装物资分别乘上整数权重 m、n，再将结果合并。负权重也允许出现，因为这份表记录的是整数增减量。\n\n已知 d 整除 a、b，要证明 d 整除任意整数线性组合 `m * a + n * b`。先处理每个加权项，再处理它们的和。"

Statement (d a b m n : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ m * a + n * b := by
  Hint "先证明 d ∣ m * a 和 d ∣ n * b，再用 `Int.dvd_add` 合并。"
  Hint (hidden := true) "`dvd_mul_of_dvd_right ha m` 与 `dvd_mul_of_dvd_right hb n` 分别给出两项的整除证明。"
  exact Int.dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)

Conclusion "公共因数整除任意整数线性组合。这一性质会在欧几里得算法、互素证明和同余运算中发挥作用。"

/-- 整除两个加数即可整除它们的和。 -/
TheoremDoc Int.dvd_add as "Int.dvd_add" in "素因数与整除"
/-- 已知 d ∣ a，可推出 d ∣ m * a。 -/
TheoremDoc dvd_mul_of_dvd_right as "dvd_mul_of_dvd_right" in "素因数与整除"
NewTheorem Int.dvd_add dvd_mul_of_dvd_right
