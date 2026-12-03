import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 9
Title "挑战：对任意失配率达到等号"
Introduction "在参数为 p 的两点概率分布上，构造一对布尔观测和一个事件，使失配概率恰为 p，且事件概率差也达到 p。\n\n两个数值等号必须由同一对观测和同一事件达到，检查构造能否同时满足。 需要回看相关练习时，可打开[把单边界合为绝对值界](../couplings/7)。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : ∃ (X Y : Fin 2 → Bool) (s : Finset Bool), (FiniteLaw.twoPoint p hp h1).mismatch X Y=p ∧ |(FiniteLaw.twoPoint p hp h1).observe X s-(FiniteLaw.twoPoint p hp h1).observe Y s|=p := by
  refine ⟨fun i => decide (i=0),fun _ => false,{true},?_,?_⟩
  · simp [FiniteLaw.mismatch,FiniteLaw.twoPoint]
  · simp [FiniteLaw.observe,FiniteLaw.twoPoint,abs_of_nonneg hp]

Conclusion "这个误差界在从零到一的每一个参数处都可达到等号。"
