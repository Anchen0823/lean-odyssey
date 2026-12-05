import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 2
Title "条件概率落在单位区间"
Introduction "调度员收到一条已知事件 b 发生的消息，准备重新计算事件 a 的概率。\n\n本课程的 `P.given a b hb` 定义为交事件概率除以 b 的概率。`hb` 保证分母严格为正。目标是分别证明所得数值不小于 0、也不大于 1。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : 0 ≤ P.given a b hb ∧ P.given a b hb ≤ 1 := by
  Hint "用 `constructor` 拆开两个界。第一支证明分子、分母非负；第二支证明分子不超过分母。"
  Hint (hidden := true) "第一支使用 `div_nonneg`；第二支用 `apply (div_le_one hb).mpr`，再复用交集概率的上界。"
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => P.nonneg i)) (le_of_lt hb)
  · apply (div_le_one hb).mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)

Conclusion "条件概率仍落在 [0,1] 中。正分母不仅保证可以进行有效的归一化，还保证除法不改变不等号的方向。"

/-- 对一个正概率条件重新归一化后的事件概率。 -/
DefinitionDoc Odyssey.FiniteLaw.given as "Odyssey.FiniteLaw.given" in "概率与统计"

/-- 当分母为正，商至多为一可以转为分子不超过分母。 -/
TheoremDoc div_le_one as "div_le_one" in "有限概率与耦合"

/-- 两个非负数相除得到非负数。 -/
TheoremDoc div_nonneg as "div_nonneg" in "有限概率与耦合"
NewDefinition Odyssey.FiniteLaw.given
NewTheorem div_le_one div_nonneg
