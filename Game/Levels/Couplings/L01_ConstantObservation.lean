import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 1
Title "常值观测的事件概率"
Introduction "气象站准备比较两台模拟器的输出。它们共用一个有限随机输入 Ω。课程中的 `P.observe X s` 表示观测 X 的输出落入事件 s 的概率。\n\n先检查最简单的模拟器：无论随机输入是什么，都报告同一个值 a。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (a : α) (s : Finset α) : P.observe (fun _ => a) s = (if a ∈ s then 1 else 0) := by
  Hint "按 `a ∈ s` 是否成立分类，展开观测概率的定义。"
  Hint (hidden := true) "`by_cases h : a ∈ s <;> simp [FiniteLaw.observe,h,P.total]`。"
  by_cases h : a ∈ s <;> simp [FiniteLaw.observe,h,P.total]

Conclusion "常值观测的输出分布集中在 a 上，因此任意事件的概率只能是 0 或 1。这里不要求原来的样本空间只有一个元素。"

/-- 同一次有限抽样落入观测事件的权重总和。 -/
DefinitionDoc Odyssey.FiniteLaw.observe as "Odyssey.FiniteLaw.observe" in "共享抽样与耦合误差"
NewDefinition Odyssey.FiniteLaw.observe
