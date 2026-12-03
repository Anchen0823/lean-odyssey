import Game.Levels.LeastSquares.L08_BiasVariance
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 9
Title "挑战：平方损失的唯一最优预测"
Introduction "对任意有限分布与实值收益，证明常数 m 使平方损失达到全局最小，当且仅当它恰为均值。\n\n“全局最小”要和每一个备选常数比较，等价式的两个方向都要成立。 需要回看相关练习时，可打开[哪一种偏币波动最大](../leastsquares/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (m : ℝ) : (∀ t : ℝ, P.mean (fun i => (X i-m)^2) ≤ P.mean (fun i => (X i-t)^2)) ↔ m = P.mean X := by
  constructor
  · intro best
    have h := best (P.mean X)
    rw [FiniteLaw.squared_loss P X m, FiniteLaw.squared_loss P X (P.mean X)] at h
    have z : (P.mean X-m)^2=0 := by nlinarith [sq_nonneg (P.mean X-m)]
    exact Eq.symm (sub_eq_zero.mp (sq_eq_zero_iff.mp z))
  · rintro rfl t
    rw [FiniteLaw.squared_loss P X (P.mean X), FiniteLaw.squared_loss P X t]
    nlinarith [sq_nonneg (P.mean X-t)]

Conclusion "一个全局最优值必须至少与均值一样好；平方偏差只能在两者相等时消失。"
