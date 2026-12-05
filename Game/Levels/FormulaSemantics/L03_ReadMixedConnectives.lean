import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 3
Title "从混合联结词恢复子证据"
Introduction "档案中一条复合条例要求「p 或 q」与 r 同时为真。当前赋值已经排除了 q，调度员要恢复其余条件的证据。\n\n先按语法树展开最外层的合取，再利用 q 的假值化简内部析取。"

Statement (v : ℕ → Bool) (p q r : Formula) (hq : q.eval v=false) (h : (Formula.both (.either p q) r).eval v=true) : p.eval v=true ∧ r.eval v=true := by
  Hint "先展开 `Formula.eval`，再用 hq 将 q 的求值替换为 false。"
  Hint (hidden := true) "`simpa [Formula.eval,hq] using h`。"
  simpa [Formula.eval,hq] using h

Conclusion "局部赋值可以让复杂公式化简为更简单的真值约束。这是布尔推理中利用已知信息的基本方式。"

/-- 两项至少一项取真时为真。 -/
DefinitionDoc Bool.or as "Bool.or" in "逻辑与等式"

/-- 两项同时取真时为真。 -/
DefinitionDoc Bool.and as "Bool.and" in "逻辑与等式"
NewDefinition Bool.or Bool.and
