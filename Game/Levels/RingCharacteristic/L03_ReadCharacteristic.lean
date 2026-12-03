import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 3
Title "从一次零等式排除特征"
Introduction "若在特征 p 的环中自然数 35 表示零，证明 p 只能为 1、5、7、35 中的一个。"

Statement (R : Type*) [Ring R] (p : ℕ) [CharP R p] (h : ((35:ℕ):R)=0) : p=1 ∨ p=5 ∨ p=7 ∨ p=35 := by
  Hint "先把环等式转成 p 整除 35。"
  Hint (hidden := true) "正数的自然数除数不大于它，于是候选检查是有限的。"
  have d := (CharP.cast_eq_zero_iff R p 35).mp h
  have bound := Nat.le_of_dvd (by decide : 0<35) d
  interval_cases p <;> norm_num at *

Conclusion "观测到的一个消失系数可以限制未知特征。"

/-- 正自然数的任一自然数因数都不超过它。 -/
TheoremDoc Nat.le_of_dvd as "Nat.le_of_dvd" in "环与商环"

/-- 给自然数或整数变量提供有限上下界，依次检查每个可能值。 -/
TacticDoc interval_cases
NewTheorem Nat.le_of_dvd
NewTactic interval_cases
