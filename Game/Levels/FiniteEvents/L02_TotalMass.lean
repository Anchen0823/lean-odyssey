import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 2
Title "全空间的权重"
Introduction "找出概率分布定义中记录归一化的位置。\n\n相关练习：[空事件的权重](../finiteevents/1)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass Finset.univ = 1 := by
  Hint "univ 包含每个样本点。输入 `exact P.total`。"
  Hint (hidden := true) "total 给出权重总和。"
  exact P.total

Conclusion "归一化把权重的单位固定为一。"

/-- 全样本空间的权重和为一。 -/
TheoremDoc Odyssey.FiniteLaw.total as "Odyssey.FiniteLaw.total" in "有限概率与耦合"
NewTheorem Odyssey.FiniteLaw.total
