import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 4
Title "交换两个观测"
Introduction "档案员将两台模拟器的编号交换了，想确认原来的失配统计是否需要重新计算。\n\n失配表示两个输出不同，不应依赖谁是第一台设备。对每个样本使用相等关系与不等关系的对称性。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X := by
  Hint "展开 mismatch，用有限和的逐项相等规则，再按 `X i=Y i` 分类。"
  Hint (hidden := true) "相等分支 `simp [same]`；不等分支用 `simp [same,Ne.symm same]`。"
  unfold FiniteLaw.mismatch
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : X i=Y i
  · simp [same]
  · simp [same,Ne.symm same]

Conclusion "失配概率对两个观测对称。这使得同一个误差预算可以同时用于两个比较方向。"

/-- 交换观测不改变失配概率。 -/
theorem OdysseyCoupling.swap {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X :=
  MyGame.Couplings.level4 P X Y

/-- 交换观测不改变失配概率。 -/
TheoremDoc OdysseyCoupling.swap as "OdysseyCoupling.swap" in "有限概率与耦合"
NewTheorem OdysseyCoupling.swap
