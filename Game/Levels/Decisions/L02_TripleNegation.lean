import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 2
Title "消去三重否定"
Introduction "档案里出现了三层否定，抄写员想知道它与普通的否定是否等价。\n\n不要把否定当作可以随意消去的符号。逐层把 `¬` 读作通向 False 的函数，再看两个方向分别需要构造什么样的证明。"

Statement (P : Prop) : (¬¬¬P) ↔ ¬P := by
  Hint "先拆开 ↔。正向引入 h 与 p 后，h 需要的是 ¬¬P 的证明。"
  Hint (hidden := true) "可以用 `fun np => np p` 构造双重否定；反向引入 np、nnp 后，直接应用 `nnp np`。"
  constructor
  · intro h p
    exact h (fun np => np p)
  · intro np nnp
    exact nnp np

Conclusion "三重否定等价于单重否定。这里没有使用双重否定消去，而是直接构造了两个方向所需的函数。"
