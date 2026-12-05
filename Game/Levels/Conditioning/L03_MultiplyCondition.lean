import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 3
Title "由条件概率还原交集"
Introduction "气象站只保留条件概率与条件事件的原始概率，却需要恢复两件事同时发生的概率。\n\n条件化时曾将交事件概率除以 `P.mass b`，现在乘回这个分母即可。题面的严格正性可以转换成非零性，供消去除法时使用。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb * P.mass b = P.mass (a ∩ b) := by
  Hint "展开 `P.given` 的含义，目标就是将除以 P.mass b 后的结果重新乘回 P.mass b。"
  Hint (hidden := true) "`exact div_mul_cancel₀ _ (ne_of_gt hb)`。"
  exact div_mul_cancel₀ _ (ne_of_gt hb)

Conclusion "乘法公式将条件概率换回原样本空间中的交事件概率。它是全概率公式和贝叶斯公式的共同基础。"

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
