import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 5
Title "互斥事件相加"
Introduction "气象站有两类互斥警报，任何一次观测都不可能同时触发二者。调度员希望计算至少触发其中一类警报的概率。\n\n事件并集的概率是并集上所有权重的和。由于 `Disjoint s t` 保证没有共同样本点，可以将这个和直接拆成两个事件的和。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : Disjoint s t) : P.mass (s ∪ t) = P.mass s + P.mass t := by
  Hint "回想有限集合的并集计数：只有无重叠时才可直接相加。这里将基数替换为权重和。"
  Hint (hidden := true) "`exact Finset.sum_union h`。"
  exact Finset.sum_union h

Conclusion "互斥事件的概率可以直接相加。互斥是关于事件有没有共同结果的条件，与统计上的独立性并不是同一个概念。"

/-- 互斥的两部分可分别求和后相加。 -/
TheoremDoc Finset.sum_union as "Finset.sum_union" in "有限概率与耦合"
NewTheorem Finset.sum_union
