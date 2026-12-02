import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 1
Title "把假设交还给目标"
Introduction "引入蕴含的前提，然后从上下文中找到目标 P。"

Statement (P : Prop) : P → P := by
  Hint "箭头右边是你最终要交出的命题。"
  Hint (hidden := true) "可以依次输入 `intro h` 和 `exact h`，观察箭头何时从目标消失。"
  intro hp
  Hint "现在目标是 P。刚引入的 {hp} 具有什么类型？"
  exact hp

Conclusion "同一个证明项可以直接用来关闭相同的目标。"

/-- 在已有假设中寻找一个类型正好等于当前目标的证明。 -/
TacticDoc assumption
NewTactic intro exact assumption
