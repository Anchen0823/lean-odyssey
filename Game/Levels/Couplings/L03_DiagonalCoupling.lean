import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 3
Title "同一个观测与自身比较"
Introduction "给定共享输入的观测 X，证明同一观测的两份输出从不会失配。\n\n相关练习：[忽略零权重样本](../couplings/2)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X : Ω → α) : P.mismatch X X=0 := by
  Hint "每个被计入失配的样本都要求两个输出不同。输入 `simp [FiniteLaw.mismatch]`。"
  Hint (hidden := true) "等式 X i=X i 逐点成立。"
  simp [FiniteLaw.mismatch]

Conclusion "这个零误差证据对应两份完全同步的观测。"

/-- 同一次抽样上两个观测不相等的总权重。 -/
DefinitionDoc Odyssey.FiniteLaw.mismatch as "Odyssey.FiniteLaw.mismatch" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.mismatch
