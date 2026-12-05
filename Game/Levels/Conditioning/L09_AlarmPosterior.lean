import Game.Levels.Conditioning.L05_SplitEvent
import Game.Levels.Conditioning.L03_MultiplyCondition
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 9
Title "挑战：稀有故障与报警"
Introduction "故障率为百分之一。故障时报警率为十分之九，正常时误报率为十分之一。求报警后确有故障的概率。\n\n已知报警率以健康状况为条件；答案以已经报警为条件。留意分母所代表的人群。 需要回看相关练习时，可打开[对独立事件进行条件化](../conditioning/7)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (fault alarm : Finset Ω) (hf : 0 < P.mass fault) (hc : 0 < P.mass faultᶜ) (ha : 0 < P.mass alarm) (prior : P.mass fault = 1/100) (hit : P.given alarm fault hf = 9/10) (falseAlarm : P.given alarm faultᶜ hc = 1/10) : P.given fault alarm ha = 1/12 := by
  have comp : P.mass faultᶜ + P.mass fault = 1 := Eq.trans (Finset.sum_compl_add_sum fault P.weight) P.total
  have each := OdysseyCondition.product P alarm fault hf
  have other := OdysseyCondition.product P alarm faultᶜ hc
  have total := OdysseyCondition.split P alarm fault
  rw [hit,prior] at each
  rw [falseAlarm] at other
  have numerator : P.mass (fault∩alarm)=9/1000 := by rw [Finset.inter_comm]; linarith
  have den : P.mass alarm=108/1000 := by linarith
  unfold FiniteLaw.given
  rw [numerator,den]
  norm_num

Conclusion "即使报警器对故障很敏感，故障稀少时许多报警仍来自正常设备。"
