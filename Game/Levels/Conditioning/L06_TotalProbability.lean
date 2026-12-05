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
Introduction "调度员分别知道故障组和正常组的报警率，也知道两组各自在全部设备中的占比，希望据此恢复总报警率。\n\n全概率公式并非直接相加两个条件概率，而是按照条件事件在原空间中的概率进行加权。题面保证 b 与 bᶜ 的概率都为正。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) (hc : 0 < P.mass bᶜ) : P.mass a = P.given a b hb*P.mass b + P.given a bᶜ hc*P.mass bᶜ := by
  Hint "将右侧两个条件概率乘积分别改写成交事件的概率。"
  Hint (hidden := true) "用 `rw [OdysseyCondition.product, OdysseyCondition.product]`，再用 `exact Eq.symm (OdysseyCondition.split P a b)`。"
  rw [OdysseyCondition.product, OdysseyCondition.product]
  exact Eq.symm (OdysseyCondition.split P a b)

Conclusion "整体事件概率是两组条件概率的加权平均。条件概率描述组内比例，乘回组的概率才能得到该组对整体的贡献。"
