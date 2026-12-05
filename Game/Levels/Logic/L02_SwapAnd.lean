import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 2
Title "交换两个条件"
Introduction "登记员要求先交船籍，再交货单，而你手里的文件顺序正好相反。\n\n`P ∧ Q` 表示 P 和 Q 都成立。`.1` 和 `.2` 分别取出左、右两份证明；你要用它们构造顺序相反的合取。"

Statement (P Q : Prop) : P ∧ Q → Q ∧ P := by
  Hint "先引入假设。结论也是合取，怎样才能让 Lean 分别检查两项？"
  Hint (hidden := true) "若假设名为 h，用 `constructor` 拆开目标，先交 `h.2`，再交 `h.1`。"
  intro h
  constructor
  · exact h.2
  · exact h.1

Conclusion "两份文件都核验完毕。证明合取必须完成两个目标，读取合取却可以直接取出所需的一项。前方的岔路只有两种可能中的一种，不再是同时成立了。"

NewTactic constructor
