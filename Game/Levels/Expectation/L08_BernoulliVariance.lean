import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 8
Title "挑战：伯努利变量的方差"
Introduction "对两点空间的一次命中收益，推导方差随命中概率变化的公式。\n\n概率 p 可以取边界值；方差公式也必须适用于退化为常数的收益。 需要回看相关练习时，可打开[方差的符号](../expectation/7)。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0) = p*(1-p) := by
  simp [FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

Conclusion "命中必然或不可能时方差为零；两种结果都有机会时出现波动。"
