import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 2
Title "消去三重否定"
Introduction "处理三层否定时判断每个假设需要哪种输入。"

Statement (P : Prop) : (¬¬¬P) ↔ ¬P := by
  Hint "正向目标需要用 P 的证据构造双重否定。"
  Hint (hidden := true) "反向只要把 ¬P 的证据交给 ¬¬P。"
  constructor
  · intro h p
    exact h (fun np => np p)
  · intro np nnp
    exact nnp np

Conclusion "这一等价式可以用函数应用直接证明。"
