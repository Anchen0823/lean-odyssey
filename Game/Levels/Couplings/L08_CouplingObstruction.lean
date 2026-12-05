import Game.Levels.Couplings.L07_CouplingBound
import Game.Levels.Couplings.L05_EventUpperBound
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 8
Title "挑战：从测得的频率排除低失配"
Introduction "同一事件在两种读数中的概率分别至少为九成、至多为一成。证明任何这样的联合观测至少有八成样本失配。\n\n比较的是同一次抽样下的两个读数。下界应对所有满足边缘约束的联合观测成立。 需要回看相关练习时，可打开[把单边界合为绝对值界](../couplings/7)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) (hi : 9/10 ≤ P.observe X s) (lo : P.observe Y s ≤ 1/10) : 4/5 ≤ P.mismatch X Y := by
  have bound := OdysseyCoupling.upper P X Y s
  linarith

Conclusion "一次事件概率的可观测差距就能给所有允许的耦合施加下界。"
