import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 3
Title "通过判定恢复证据"
Introduction "这次档案员拥有一台能够判定 P 的检验装置。它会给出 P 的证明，或者给出 ¬P 的证明。\n\n`[Decidable P]` 是题面提供的类型类实例。有了它，就可以对 P 的真假作分类讨论，并从 ¬¬P 排除否定分支。"

Statement (P : Prop) [Decidable P] : ¬¬P → P := by
  Hint "引入双重否定假设 h，再用 `by_cases p : P` 分成两个分支。"
  Hint (hidden := true) "P 成立时直接使用 p；P 不成立时 `h p` 证明 False，用 `False.elim` 得到目标。"
  intro h
  by_cases p : P
  · exact p
  · exact False.elim (h p)

Conclusion "可判定性让双重否定消去变得可行。没有这项条件时，不能把刚才的证明机械套用到任意命题上。"
