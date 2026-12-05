import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 2
Title "全空间的权重"
Introduction "气象站的档案员需要核验整个样本空间的总概率。`Finset.univ` 是包含有限类型 Ω 中所有元素的有限集合。\n\n`FiniteLaw` 不只是一个权重函数，还包含总权重为 1 的归一化证明。这个性质已经写入分布 P 的定义，不必重新从各个权重计算。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass Finset.univ = 1 := by
  Hint "展开 `P.mass Finset.univ` 后，目标就是整个样本空间的权重和等于 1。查找 P 的相应字段。"
  Hint (hidden := true) "`exact P.total`。"
  exact P.total

Conclusion "所有可能结果的概率总和为 1。归一化保证了概率的尺度；后面估计任意事件的概率上界时，会使用这一总量限制。"

/-- 全样本空间的权重和为一。 -/
TheoremDoc Odyssey.FiniteLaw.total as "Odyssey.FiniteLaw.total" in "有限概率与耦合"
NewTheorem Odyssey.FiniteLaw.total
