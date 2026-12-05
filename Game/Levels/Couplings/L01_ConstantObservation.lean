import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 1
Title "常值观测的事件概率"
Introduction "若每个样本都输出同一个 a，计算事件 s 的观测概率，区分 a 是否属于 s。\n\n相关练习：[对独立事件进行条件化](../conditioning/7)、[两个收益相加后的方差](../covariance/7)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (a : α) (s : Finset α) : P.observe (fun _ => a) s = (if a ∈ s then 1 else 0) := by
  Hint "按 a 是否属于 s 分情况。输入 `by_cases h : a ∈ s <;> simp [FiniteLaw.observe,h,P.total]`。"
  Hint (hidden := true) "所有样本权重加起来等于一。"
  by_cases h : a ∈ s <;> simp [FiniteLaw.observe,h,P.total]

Conclusion "下游只看到一个固定输出时，每个事件的概率都只能是零或一。"

/-- 同一次有限抽样落入观测事件的权重总和。 -/
DefinitionDoc Odyssey.FiniteLaw.observe as "Odyssey.FiniteLaw.observe" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.observe
