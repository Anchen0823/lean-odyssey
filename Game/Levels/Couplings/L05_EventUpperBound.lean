import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 5
Title "单边事件误差"
Introduction "气象站发现 X 与 Y 在部分共享样本上报告不同结果。调度员想用失配概率为某个输出事件的概率差建立上界。\n\n对每个样本分别核验三项贡献：X 落入事件、Y 落入事件，以及 X 与 Y 失配。如果两者相同，事件贡献相同；如果不同，失配项足以补上可能的差距。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y := by
  Hint "展开 observe 与 mismatch，把右侧两个有限和合并，再用 `Finset.sum_le_sum`。"
  Hint (hidden := true) "先按 `X i=Y i` 分类，不等分支再检查两者是否分别属于 s，使用 `P.nonneg i` 化简。"
  unfold FiniteLaw.observe FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : X i=Y i
  · simp [e]
  · by_cases a : X i ∈ s <;> by_cases b : Y i ∈ s <;> simp [a,b,e,P.nonneg i]

Conclusion "任一事件在 X 中的概率，不超过它在 Y 中的概率加失配概率。这项估计把逐样本的输出比较变成了分布层面的保证。"

/-- 任意事件的单向概率差由失配概率控制。 -/
theorem OdysseyCoupling.upper {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y :=
  MyGame.Couplings.level5 P X Y s

/-- 任意事件的单向概率差由失配概率控制。 -/
TheoremDoc OdysseyCoupling.upper as "OdysseyCoupling.upper" in "有限概率与耦合"
NewTheorem OdysseyCoupling.upper
