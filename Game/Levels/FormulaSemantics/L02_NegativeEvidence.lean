import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 2
Title "用假值解释否定"
Introduction "证明一个否定公式取真，当且仅当被否定的子公式在相同赋值下取假。\n\n相关练习：[从赋值表读取原子](../formulasemantics/1)。"

Statement (v : ℕ → Bool) (p : Formula) : (Formula.neg p).eval v=true ↔ p.eval v=false := by
  Hint "子公式只有两个可能的布尔值。输入 `cases h : p.eval v <;> simp [Formula.eval,h]`。"
  Hint (hidden := true) "可以按子公式的值分情况检查。"
  cases h : p.eval v <;> simp [Formula.eval,h]

Conclusion "布尔假值可以作为真值表中的否定证据。"

/-- 将真和假互换的布尔操作。 -/
DefinitionDoc Bool.not as "Bool.not" in "逻辑与等式"
NewDefinition Bool.not
