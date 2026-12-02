import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 3
Title "通过判定恢复证据"
Introduction "给定 P 的判定实例，从排除 ¬P 得到 P。"

Statement (P : Prop) [Decidable P] : ¬¬P → P := by
  Hint "分支 P 成立时已有目标，另一个分支与输入冲突。"
  Hint (hidden := true) "用 by_cases p : P 拆分。"
  intro h
  by_cases p : P
  · exact p
  · exact False.elim (h p)

Conclusion "在可判定命题上能把双重否定还原为正面证据。"
