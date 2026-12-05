import Game.Levels.Couplings.L07_CouplingBound
import Game.Levels.Couplings.L05_EventUpperBound
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 8
Title "挑战：从测得的频率排除低失配"
Introduction "两台模拟器对同一事件报告了明显不同的概率：第一台至少为九成，第二台至多为一成。工程师希望检查是否有可能让它们在共享输入下几乎总是输出相同结果。\n\n这是独立挑战。请证明任何满足这些条件的联合观测，其失配概率至少为八成。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) (hi : 9/10 ≤ P.observe X s) (lo : P.observe Y s ≤ 1/10) : 4/5 ≤ P.mismatch X Y := by
  have bound := OdysseyCoupling.upper P X Y s
  linarith

Conclusion "单边事件界说明，观测到的概率差本身就是失配率的下界。无需枚举联合分布，也能排除过低的失配预算。"
