import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 3
Title "同一个观测与自身比较"
Introduction "工程师将同一台模拟器的输出复制成两份，用来校准两台设备之间的比较方法。\n\n`P.mismatch X Y` 表示共享随机输入下，X 与 Y 输出不相等的概率。这次两个观测完全相同，所以任何样本都不会失配。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X : Ω → α) : P.mismatch X X=0 := by
  Hint "展开 `FiniteLaw.mismatch`，观察每个样本的失配条件。"
  Hint (hidden := true) "`simp [FiniteLaw.mismatch]`。"
  simp [FiniteLaw.mismatch]

Conclusion "同一观测与自身的失配概率为零。这是共享随机输入的最简单耦合，也是后续误差比较的基准。"

/-- 同一次抽样上两个观测不相等的总权重。 -/
DefinitionDoc Odyssey.FiniteLaw.mismatch as "Odyssey.FiniteLaw.mismatch" in "共享抽样与耦合误差"
NewDefinition Odyssey.FiniteLaw.mismatch
