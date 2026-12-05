import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 6
Title "由一个失败前提排除合取"
Introduction "至少一个条件不能成立时，证明两个条件不能同时成立。\n\n相关练习：[在两个前提与一个合取间转换](../decisions/5)。"

Statement (P Q : Prop) : (¬P ∨ ¬Q) → ¬(P ∧ Q) := by
  Hint "要证明 False，先检查哪一个否定可用。输入 `intro choice both`。"
  Hint (hidden := true) "对否定的析取进行分类讨论。"
  intro choice both
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {choice} with np | nq`。"
  rcases choice with np | nq
  ·
    Hint (strict := true) "从 `{np}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {np} {both}.1`。"
    exact np both.1
  ·
    Hint (strict := true) "从 `{nq}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {nq} {both}.2`。"
    exact nq both.2

Conclusion "这个方向不需要判定 P 或 Q。"
