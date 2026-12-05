import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 1
Title "把假设交还给目标"
Introduction "引入蕴含的前提，然后从上下文中找到目标 P。\n\n目标 `P → Q` 读作“给我 P 的证明，我来证明 Q”。输入 `intro h` 并按回车，左边会多出名为 h 的假设，右边留下要证明的结论。若目标正好是 h 的类型，下一行输入 `exact h`。也可以用 `assumption` 让 Lean 在已有假设中寻找。\n\n每次在底部输入一行，按回车后读“当前目标”。想看下一行的具体写法，可以展开更多提示。"

Statement (P : Prop) : P → P := by
  Hint "先输入 `intro h`。箭头左边的 P 会成为名叫 h 的假设，箭头右边的 P 会成为新目标。"
  Hint (hidden := true) "h 是你给证明起的名字。换一个名字也可以，下一步在左栏里找它。"
  intro hp
  Hint "现在目标是 P。刚引入的 {hp} 具有什么类型？输入 `exact {hp}`。"
  exact hp

Conclusion "同一个证明项可以直接用来关闭相同的目标。"

/-- 在已有假设中寻找一个类型正好等于当前目标的证明。 -/
TacticDoc assumption
NewTactic intro exact assumption
