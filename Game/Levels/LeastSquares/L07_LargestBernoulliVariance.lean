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
Introduction "气象站调整一次命中实验的概率 p。工程师不仅想知道可能的最大方差，还想确定哪个 p 能达到它。\n\n先将局部定义 V 化为此前概率章节的公式 p(1-p)，再分别证明上界与取等条件。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : let V := (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0); V ≤ 1/4 ∧ (V = 1/4 ↔ p=1/2) := by
  Hint "先建立 `V = p*(1-p)` 的等式，改写后观察 1/4 与 p*(1-p) 的差。"
  Hint (hidden := true) "展开两点模型，再用 `(p-1/2)^2` 的非负性证明上界；取等时利用平方为零的判据。"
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

Conclusion "伯努利方差在 p=1/2 时达到唯一最大值 1/4。将二次式与完全平方联系起来，可以同时处理最优值和唯一性。"
