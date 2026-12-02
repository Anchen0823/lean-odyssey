import Game.Metadata
import Lean

World "Quantifiers"
Level 1
Title "逆否推理"
Introduction "从一个正向蕴含得到反向的否定蕴含。"

Statement (P Q : Prop) (f : P → Q) : ¬ Q → ¬ P := by
  Hint "证明 ¬ P 时先假设 P，看看 f 能产生什么。"
  Hint (hidden := true) "引入 hn : ¬ Q 与 hp : P，试着将 f hp 交给 hn。"
  intro hn hp
  exact hn (f hp)

Conclusion "否定命题可以接受一个前提并返回矛盾。"
