import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 4
Title "一侧已被排除"
Introduction "排除 P 后，P 或 Q 的真值完全取决于 Q。"

Statement (P Q : Prop) (hn : ¬ P) : (P ∨ Q) ↔ Q := by
  Hint "一个 iff 要做两个方向。遇到被排除的分支时，先构造 False。"
  Hint (hidden := true) "若 hp : P，则 hn hp : False。False.elim 可以给出所需的 Q。"
  constructor
  · intro h
    rcases h with hp | hq
    · exact False.elim (hn hp)
    · exact hq
  · intro hq
    right
    exact hq

Conclusion "反向只需选择右分支，正向用否定排除了左分支。"

NewTheorem False.elim
