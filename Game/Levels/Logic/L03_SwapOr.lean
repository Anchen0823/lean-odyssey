import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 3
Title "两条可能的路"
Introduction "已知两种可能之一成立，证明顺序调换后的析取。"

Statement (P Q : Prop) : P ∨ Q → Q ∨ P := by
  Hint "合取可同时取两项。析取需要分别讨论给你的那一项。"
  Hint (hidden := true) "用 `rcases h with hp | hq`，然后逐个决定输出分支。"
  intro h
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

Conclusion "每个输入分支都给出了构造输出所需的一项。"

NewTactic rcases left right
