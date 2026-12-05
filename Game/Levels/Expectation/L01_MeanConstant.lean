import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 1
Title "常量的期望"
Introduction "概率之境的调度员开始比较不同天气下的运输收益。课程使用 `P.mean X` 表示有限分布 P 下随机变量 X 的期望，也就是每个样本的权重乘对应收益后再求和。\n\n第一笔收益与天气无关，无论发生什么结果都得到常数 c。把这个常数从有限和中提出来，再使用总权重为 1。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (c : ℝ) : P.mean (fun _ => c) = c := by
  Hint "展开 `FiniteLaw.mean`，每个样本项都是 P.weight i * c。寻找将相同右因子提出求和的规则。"
  Hint (hidden := true) "用 `simp only [FiniteLaw.mean, ← Finset.sum_mul, P.total, one_mul]`。"
  simp only [FiniteLaw.mean, ← Finset.sum_mul, P.total, one_mul]

Conclusion "常数随机变量的期望就是它本身。归一化确保加权平均不会改变一个处处相同的数值。"

/-- 按样本概率对实数值收益求加权和。 -/
DefinitionDoc Odyssey.FiniteLaw.mean as "Odyssey.FiniteLaw.mean" in "概率与统计"

/-- 把右侧的同一因子移入或移出有限和。 -/
TheoremDoc Finset.sum_mul as "Finset.sum_mul" in "期望与协方差"
NewDefinition Odyssey.FiniteLaw.mean
NewTheorem Finset.sum_mul
