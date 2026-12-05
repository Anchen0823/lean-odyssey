import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 1
Title "从证据排除反证"
Introduction "港口档案员已经拿到一份证明 P 的凭证，却有人坚持 P 不可能成立。你需要解释为什么这种否定无法成立。\n\nLean 中 `¬P` 是 `P → False`，因此 `¬¬P` 的证明需要接收一个否定 P 的假设，并从中得到矛盾。"

Statement (P : Prop) : P → ¬¬P := by
  Hint "先引入 P 的证明，再引入 ¬P。此时目标是什么？"
  Hint (hidden := true) "若两个假设分别叫 p 和 np，用 `exact np p`。"
  intro p np
  exact np p

Conclusion "正面证据可以推出双重否定，不需要先判定 P。这是构造性逻辑中始终有效的方向。"
