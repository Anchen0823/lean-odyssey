import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 6
Title "由一个失败前提排除合取"
Introduction "至少一个条件不能成立时，证明两个条件不能同时成立。"

Statement (P Q : Prop) : (¬P ∨ ¬Q) → ¬(P ∧ Q) := by
  Hint "要证明 False，先检查哪一个否定可用。"
  Hint (hidden := true) "对否定的析取进行分类讨论。"
  intro choice both
  rcases choice with np | nq
  · exact np both.1
  · exact nq both.2

Conclusion "这个方向不需要判定 P 或 Q。"
