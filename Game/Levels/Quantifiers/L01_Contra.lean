import Game.Metadata
import Lean

World "Quantifiers"
Level 1
Title "逆否推理"
Introduction "从一个正向蕴含得到反向的否定蕴含。\n\n相关练习：[搬运一个见证](../logic/6)。"

Statement (P Q : Prop) (f : P → Q) : ¬ Q → ¬ P := by
  Hint "证明 ¬ P 时先假设 P，看看 f 能产生什么。输入 `intro hn hp`。"
  Hint (hidden := true) "引入 hn : ¬ Q 与 hp : P，试着将 f hp 交给 hn。"
  intro hn hp
  Hint (strict := true) "从 `{hn}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {hn} (f {hp})`。"
  exact hn (f hp)

Conclusion "否定命题可以接受一个前提并返回矛盾。"
