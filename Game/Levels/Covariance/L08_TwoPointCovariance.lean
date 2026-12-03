import Game.Levels.Covariance.L05_ProductMoment
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 8
Title "挑战：同一偏币上的两个收益"
Introduction "两个收益都依赖同一枚偏币。推导它们的协方差与两个收益差、以及 p 和 1-p 的关系。\n\n两份收益共享同一次掷币结果。写出正面、反面时各自的收益再读目标。 需要回看相关练习时，可打开[两个收益相加后的方差](../covariance/7)。"

Statement (p u v a b : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).cov (fun i => if i=0 then u else v) (fun i => if i=0 then a else b) = p*(1-p)*(u-v)*(a-b) := by
  simp [FiniteLaw.cov, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

Conclusion "若两个收益差的符号相反，这两个收益会反向波动。"
