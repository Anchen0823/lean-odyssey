import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 7
Title "比较两枚偏币"
Introduction "气象站用两枚偏币测试概率模型。每枚硬币只有 0、1 两种结果，第一枚落在 0 的概率为 p，第二枚为 q。\n\n`FiniteLaw.twoPoint p hp hp'` 构造一个两点分布，其零号样本权重为 p，另一点权重为 1-p。hp、hp' 保证 p 在合法概率范围内。"

Statement (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) : (FiniteLaw.twoPoint p hp hp').mass {0} ≤ (FiniteLaw.twoPoint q hq hq').mass {0} ↔ p ≤ q := by
  Hint "分别展开两个分布与单点事件的概率，检查是否只剩 p 与 q 的大小比较。"
  Hint (hidden := true) "使用 `simp [FiniteLaw.mass, FiniteLaw.twoPoint]`。"
  simp [FiniteLaw.mass, FiniteLaw.twoPoint]

Conclusion "即使事件集合完全一样，换一个概率分布也可能得到不同概率。事件描述哪些结果满足条件，分布决定这些结果各自有多大权重。"

/-- 有限两点分布，零号结果取权重 p，一号结果取权重 1-p。 -/
DefinitionDoc Odyssey.FiniteLaw.twoPoint as "Odyssey.FiniteLaw.twoPoint" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.twoPoint
