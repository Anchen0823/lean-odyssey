import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 8
Title "挑战：伯努利变量的方差"
Introduction "调度员回到只有成功和失败两种结果的模型：成功收益为 1，失败收益为 0，成功概率为 p。\n\n这是独立挑战。请根据题面中的两点分布和方差定义，证明伯努利变量的方差等于 p*(1-p)。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0) = p*(1-p) := by
  simp [FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

Conclusion "伯努利变量的均值为 p，将两种结果的平方偏差分别按 p、1-p 加权即可得到方差公式。当 p 等于 0 或 1 时没有不确定性，方差也为零。"
