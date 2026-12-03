import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 2
Title "条件概率落在单位区间"
Introduction "条件事件概率严格为正，核对给定它之后任一事件的概率仍在零和一之间。\n\n相关练习：[交事件的概率上限](../conditioning/1)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : 0 ≤ P.given a b hb ∧ P.given a b hb ≤ 1 := by
  Hint "分子非负，同时不超过分母。输入 `constructor`。"
  Hint (hidden := true) "除以严格正数保持比较方向。"
  constructor
  ·
    Hint (strict := true) "这一步可用 `div_nonneg`。两个非负数相除得到非负数。"
    Hint (strict := true) (hidden := true) "输入 `exact div_nonneg (Finset.sum_nonneg (fun i _ => P.nonneg i)) (le_of_lt hb)`。"
    exact div_nonneg (Finset.sum_nonneg (fun i _ => P.nonneg i)) (le_of_lt hb)
  ·
    Hint (strict := true) "这一步可用 `div_le_one`。当分母为正，商至多为一可以转为分子不超过分母。输入 `apply (div_le_one hb).mpr`。"
    apply (div_le_one hb).mpr
    Hint (strict := true) "这一步可用 `Finset.sum_le_sum_of_subset_of_nonneg`。增加非负项的有限和不会减少。"
    Hint (strict := true) (hidden := true) "输入 `exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)`。"
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)

Conclusion "正分母使归一化有明确的数学含义。"

/-- 对一个正概率条件重新归一化后的事件概率。 -/
DefinitionDoc Odyssey.FiniteLaw.given as "Odyssey.FiniteLaw.given" in "概率与统计"

/-- 当分母为正，商至多为一可以转为分子不超过分母。 -/
TheoremDoc div_le_one as "div_le_one" in "有限概率与耦合"

/-- 两个非负数相除得到非负数。 -/
TheoremDoc div_nonneg as "div_nonneg" in "有限概率与耦合"
NewDefinition Odyssey.FiniteLaw.given
NewTheorem div_le_one div_nonneg
