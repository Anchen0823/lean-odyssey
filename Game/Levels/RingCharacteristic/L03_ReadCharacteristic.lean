import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 3
Title "从一次零等式排除特征"
Introduction "若在特征 p 的环中自然数 35 表示零，证明 p 只能为 1、5、7、35 中的一个。\n\n当自然数或整数变量已有有限上下界时，输入 `interval_cases p` 可以为每个可能值各建一个分支。记号 `<;>` 表示对刚生成的所有子目标执行右侧策略。\n\n相关练习：[自然数读数的碰撞](../ringcharacteristic/2)。"

Statement (R : Type*) [Ring R] (p : ℕ) [CharP R p] (h : ((35:ℕ):R)=0) : p=1 ∨ p=5 ∨ p=7 ∨ p=35 := by
  Hint "先把环等式转成 p 整除 35。输入 `have d := (CharP.cast_eq_zero_iff R p 35).mp h`。"
  Hint (hidden := true) "正数的自然数除数不大于它，于是候选检查是有限的。"
  have d := (CharP.cast_eq_zero_iff R p 35).mp h
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have bound := Nat.le_of_dvd (by decide : 0<35) {d}`。"
  have bound := Nat.le_of_dvd (by decide : 0<35) d
  Hint (strict := true) "依据已知整数范围，逐个检查可能的数值。"
  Hint (strict := true) (hidden := true) "输入 `interval_cases p <;> norm_num at *`。"
  interval_cases p <;> norm_num at *

Conclusion "观测到的一个消失系数可以限制未知特征。"

/-- 正自然数的任一自然数因数都不超过它。 -/
TheoremDoc Nat.le_of_dvd as "Nat.le_of_dvd" in "环与商环"

/-- 给自然数或整数变量提供有限上下界，依次检查每个可能值。 -/
TacticDoc interval_cases
NewTheorem Nat.le_of_dvd
NewTactic interval_cases
