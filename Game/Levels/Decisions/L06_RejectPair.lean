import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 6
Title "由一个失败前提排除合取"
Introduction "港口收到一条消息：两项检查中至少有一项失败，但消息没有说明究竟是哪项。你要证明两项检查不可能同时通过。\n\n这里已经有否定的析取，不必另外判定 P、Q。假设两项同时成立，再分析已知的失败分支。"

Statement (P Q : Prop) : (¬P ∨ ¬Q) → ¬(P ∧ Q) := by
  Hint "引入析取 choice 与合取 both，目标变成 False。"
  Hint (hidden := true) "用 `rcases choice with np | nq`，分别将 `both.1`、`both.2` 交给对应的否定证明。"
  intro choice both
  rcases choice with np | nq
  · exact np both.1
  · exact nq both.2

Conclusion "从至少一项不成立，可以构造出合取的否定。这一方向的德摩根关系不需要排中律或额外的可判定性。"
