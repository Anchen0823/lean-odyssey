import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 3
Title "通过判定恢复证据"
Introduction "给定 P 的判定实例，从排除 ¬P 得到 P。\n\n相关练习：[消去三重否定](../decisions/2)。"

Statement (P : Prop) [Decidable P] : ¬¬P → P := by
  Hint "分支 P 成立时已有目标，另一个分支与输入冲突。输入 `intro h`。"
  Hint (hidden := true) "用 by_cases p : P 拆分。"
  intro h
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases p : P`。"
  by_cases p : P
  ·
    Hint (strict := true) "对照左栏与目标。`{p}` 的类型正好是要交出的结论。输入 `exact {p}`。"
    exact p
  ·
    Hint (strict := true) "这一步可用 `False.elim`。从一个矛盾可以得到任意命题。输入 `exact False.elim ({h} {p})`。"
    exact False.elim (h p)

Conclusion "在可判定命题上能把双重否定还原为正面证据。"
