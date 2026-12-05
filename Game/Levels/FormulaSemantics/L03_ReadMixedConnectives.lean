import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 3
Title "从混合联结词恢复子证据"
Introduction "在 q 为假的赋值下，若 p 或 q 为真且 r 为真，恢复 p 和 r 都为真的证据。\n\n相关练习：[用假值解释否定](../formulasemantics/2)。"

Statement (v : ℕ → Bool) (p q r : Formula) (hq : q.eval v=false) (h : (Formula.both (.either p q) r).eval v=true) : p.eval v=true ∧ r.eval v=true := by
  Hint "先展开最外面的合取。输入 `simpa [Formula.eval,hq] using h`。"
  Hint (hidden := true) "q 为假时，p 或 q 的值就是 p 的值。"
  simpa [Formula.eval,hq] using h

Conclusion "给定的局部赋值能排除析取中的一个分支。"

/-- 两项至少一项取真时为真。 -/
DefinitionDoc Bool.or as "Bool.or" in "逻辑与等式"

/-- 两项同时取真时为真。 -/
DefinitionDoc Bool.and as "Bool.and" in "逻辑与等式"
NewDefinition Bool.or Bool.and
