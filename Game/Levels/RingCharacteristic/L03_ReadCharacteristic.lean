import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 3
Title "从一次零等式排除特征"
Introduction "神殿的一台计算器缺少特征说明，但维修师观察到自然数 35 在环中的像为零。他想缩小可能的特征范围。\n\n先把这份观测转成自然数整除关系，再利用正数 35 的因数必须在有限范围内这一性质进行核验。"

Statement (R : Type*) [Ring R] (p : ℕ) [CharP R p] (h : ((35:ℕ):R)=0) : p=1 ∨ p=5 ∨ p=7 ∨ p=35 := by
  Hint "先用 `(CharP.cast_eq_zero_iff R p 35).mp h` 取得整除证明。"
  Hint (hidden := true) "通过 `Nat.le_of_dvd` 将候选限制在不超过 35 的范围，再用 `interval_cases p <;> norm_num at *`。"
  have d := (CharP.cast_eq_zero_iff R p 35).mp h
  have bound := Nat.le_of_dvd (by decide : 0<35) d
  interval_cases p <;> norm_num at *

Conclusion "35 为零意味着特征整除 35，所以候选是 1、5、7、35。这里允许一般环，不能未经证明就排除特征 1 或合数特征。"

/-- 正自然数的任一自然数因数都不超过它。 -/
TheoremDoc Nat.le_of_dvd as "Nat.le_of_dvd" in "环与商环"

/-- 给自然数或整数变量提供有限上下界，依次检查每个可能值。 -/
TacticDoc interval_cases
NewTheorem Nat.le_of_dvd
NewTactic interval_cases
