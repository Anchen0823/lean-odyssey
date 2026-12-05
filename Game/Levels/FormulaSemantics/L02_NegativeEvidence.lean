import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 2
Title "用假值解释否定"
Introduction "档案员给一条条例加上否定记号，要求检查新公式什么时候为真。\n\n`Formula.neg p` 是语法树中的否定节点，其求值对 p 的布尔值取反。这里要证明布尔值等于 true 与原值等于 false 的等价，而不是直接操作 Prop 中的否定。"

Statement (v : ℕ → Bool) (p : Formula) : (Formula.neg p).eval v=true ↔ p.eval v=false := by
  Hint "对 `p.eval v` 的值分类，分别检查 true 和 false。"
  Hint (hidden := true) "`cases h : p.eval v <;> simp [Formula.eval,h]`。"
  cases h : p.eval v <;> simp [Formula.eval,h]

Conclusion "语法上的否定通过布尔取反解释。枚举两个布尔值即可验证这条语义规则。"

/-- 将真和假互换的布尔操作。 -/
DefinitionDoc Bool.not as "Bool.not" in "逻辑与等式"
NewDefinition Bool.not
