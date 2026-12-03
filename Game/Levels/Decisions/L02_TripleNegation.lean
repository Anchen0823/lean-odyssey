import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 2
Title "消去三重否定"
Introduction "处理三层否定时判断每个假设需要哪种输入。\n\n相关练习：[从证据排除反证](../decisions/1)。"

Statement (P : Prop) : (¬¬¬P) ↔ ¬P := by
  Hint "正向目标需要用 P 的证据构造双重否定。输入 `constructor`。"
  Hint (hidden := true) "反向只要把 ¬P 的证据交给 ¬¬P。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h p`。"
    intro h p
    Hint (strict := true) "从 `{h}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
    Hint (strict := true) (hidden := true) "输入 `exact {h} (fun np => np {p})`。"
    exact h (fun np => np p)
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro np nnp`。"
    intro np nnp
    Hint (strict := true) "从 `{nnp}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {nnp} {np}`。"
    exact nnp np

Conclusion "这一等价式可以用函数应用直接证明。"
