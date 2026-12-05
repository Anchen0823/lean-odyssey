import Game.Levels.Conditioning.L05_SplitEvent
import Game.Levels.Conditioning.L03_MultiplyCondition
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 6
Title "混合两个条件分布"
Introduction "将某个事件的概率写成两个条件概率的加权平均。\n\n相关练习：[依条件事件划分总量](../conditioning/5)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) (hc : 0 < P.mass bᶜ) : P.mass a = P.given a b hb*P.mass b + P.given a bᶜ hc*P.mass bᶜ := by
  Hint "分别把两项乘积变回交集概率。输入 `rw [OdysseyCondition.product, OdysseyCondition.product]`。"
  Hint (hidden := true) "使用刚证明的乘法公式和事件分解。"
  rw [OdysseyCondition.product, OdysseyCondition.product]
  Hint (strict := true) "这一步可用 `Eq.symm`。将等式方向翻转。"
  Hint (strict := true) (hidden := true) "输入 `exact Eq.symm (OdysseyCondition.split P a b)`。"
  exact Eq.symm (OdysseyCondition.split P a b)

Conclusion "整体概率可以由两组条件概率及各组权重重建。"
