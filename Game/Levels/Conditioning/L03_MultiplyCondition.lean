import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 3
Title "由条件概率还原交集"
Introduction "从定义消去归一化的分母，得到条件概率的乘法公式。\n\n相关练习：[条件概率落在单位区间](../conditioning/2)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb * P.mass b = P.mass (a ∩ b) := by
  Hint "条件事件的正概率提供非零性。"
  Hint (hidden := true) "div_mul_cancel₀ 需要证明分母不为零。 输入 `exact div_mul_cancel₀ _ (ne_of_gt hb)`。"
  exact div_mul_cancel₀ _ (ne_of_gt hb)

Conclusion "乘法公式把条件分布中的概率换回原空间。"

/-- 将条件概率乘回条件事件的概率，得到原空间里交事件的概率。 -/
theorem OdysseyCondition.product {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb * P.mass b = P.mass (a ∩ b) :=
  MyGame.Conditioning.level3 P a b hb

/-- 将条件概率乘回条件事件的概率，得到原空间里交事件的概率。 -/
TheoremDoc OdysseyCondition.product as "OdysseyCondition.product" in "有限概率与耦合"

/-- 非零分母除后再乘可消去。 -/
TheoremDoc div_mul_cancel₀ as "div_mul_cancel₀" in "有限概率与耦合"

/-- 由一个明确的正数条件取得非零条件。 -/
TheoremDoc ne_of_gt as "ne_of_gt" in "有限概率与耦合"
NewTheorem OdysseyCondition.product div_mul_cancel₀ ne_of_gt
