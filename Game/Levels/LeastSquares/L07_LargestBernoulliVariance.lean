import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 7
Title "哪一种偏币波动最大"
Introduction "把两点命中收益的方差限制在四分之一，并给出取等时的概率参数。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : let V := (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0); V ≤ 1/4 ∧ (V = 1/4 ↔ p=1/2) := by
  Hint "从概率课程的伯努利方差公式开始。"
  Hint (hidden := true) "展开两点均值后用 (p-1/2)^2 识别余量。"
  have value : V = p*(1-p) := by
    simp [V, FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
    ring
  rw [value]
  constructor
  · nlinarith [sq_nonneg (p-1/2)]
  · constructor
    · intro h
      have z : (p-1/2)^2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    · rintro rfl
      norm_num

Conclusion "使命中与未命中同样可能的分布达到唯一最大方差。"
