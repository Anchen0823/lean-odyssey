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
Introduction "设备故障率为 1%，故障时报警率为 90%，正常时误报率为 10%。气象站收到报警，调度员希望判断报警后真正发生故障的概率。\n\n这是独立综合挑战。题面中的 prior 是先验故障率，hit 与 falseAlarm 分别对应两组设备的条件报警率。请在有限概率模型中证明指定的后验概率。"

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

Conclusion "按 1000 台设备的期望数量理解：约 9 台故障设备报警，约 99 台正常设备误报，因此故障报警占全部 108 次报警的 1/12。高灵敏度并不意味着每次报警都很可能是故障；先验发生率同样重要。"
