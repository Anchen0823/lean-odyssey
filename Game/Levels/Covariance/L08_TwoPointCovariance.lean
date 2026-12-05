import Game.Levels.Covariance.L05_ProductMoment
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 8
Title "挑战：同一偏币上的两个收益"
Introduction "气象站在同一枚偏币的两个结果上记录两笔收益，第一笔分别为 u、v，第二笔分别为 a、b。\n\n这是独立挑战。请利用两点分布的定义证明题面中的协方差公式，并留意两笔收益共享的是同一次随机结果。"

Statement (p u v a b : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).cov (fun i => if i=0 then u else v) (fun i => if i=0 then a else b) = p*(1-p)*(u-v)*(a-b) := by
  simp [FiniteLaw.cov, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

Conclusion "当 0<p<1 时，协方差的符号由两个收益差的乘积决定。差同号意味着同向波动，异号意味着反向波动；若概率为 0 或 1，则没有随机波动。"
