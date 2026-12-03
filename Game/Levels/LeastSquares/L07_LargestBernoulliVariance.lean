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
Introduction "把两点命中收益的方差限制在四分之一，并给出取等时的概率参数。\n\n相关练习：[两点模型的平方损失](../leastsquares/6)。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : let V := (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0); V ≤ 1/4 ∧ (V = 1/4 ↔ p=1/2) := by
  Hint "从概率课程的伯努利方差公式开始。"
  Hint (hidden := true) "展开两点均值后用 (p-1/2)^2 识别余量。 输入 `have value : V = p*(1-p) := by simp [V, FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]; ring`。"
  have value : V = p*(1-p) := by
    simp [V, FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
    ring
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{value}]`。"
  rw [value]
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "把含乘法的等式或不等式与已有条件一起整理。方括号中的事实也参与计算。输入 `nlinarith [sq_nonneg (p-1/2)]`。"
    nlinarith [sq_nonneg (p-1/2)]
  ·
    Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
    constructor
    ·
      Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
      intro h
      Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have z : (p-1/2)^2 = 0 := by nlinarith`。"
      have z : (p-1/2)^2 = 0 := by nlinarith
      Hint (strict := true) "这条等价式从左往右使用。.mp 后面的证据要与等价式的左边匹配。输入 `exact sub_eq_zero.mp (sq_eq_zero_iff.mp {z})`。"
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    ·
      Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro rfl`。"
      rintro rfl
      Hint (strict := true) "让 Lean 核对目标中的具体数值。输入 `norm_num`。"
      norm_num

Conclusion "使命中与未命中同样可能的分布达到唯一最大方差。"
