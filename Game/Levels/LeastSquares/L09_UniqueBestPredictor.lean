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
Introduction "测量站迎来最终验收：为任意有限分布选择常数预测 m，并要求它的平均平方损失不大于所有其他常数预测。\n\n这是独立挑战。请证明这种全局最优性恰好等价于 m 是随机变量的均值。"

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

Conclusion "若 m 全局最优，它就不能比均值产生更大损失；偏差平方的非负性迫使 m 等于均值。反过来，均值使偏差项为零，因而确实全局最优。"
