import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 7
Title "比较两枚偏币"
Introduction "模型将概率参数分给零号结果。比较两个模型投中零号的概率。\n\n相关练习：[失效与成功的概率](../finiteevents/6)。"

Statement (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) : (FiniteLaw.twoPoint p hp hp').mass {0} ≤ (FiniteLaw.twoPoint q hq hq').mass {0} ↔ p ≤ q := by
  Hint "两个事件的样本编号相同，分布参数不同。输入 `simp [FiniteLaw.mass, FiniteLaw.twoPoint]`。"
  Hint (hidden := true) "展开单点有限和和 twoPoint。"
  simp [FiniteLaw.mass, FiniteLaw.twoPoint]

Conclusion "同一个事件在不同分布下有不同概率。"

/-- 有限两点分布，零号结果取权重 p，一号结果取权重 1-p。 -/
DefinitionDoc Odyssey.FiniteLaw.twoPoint as "Odyssey.FiniteLaw.twoPoint" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.twoPoint
