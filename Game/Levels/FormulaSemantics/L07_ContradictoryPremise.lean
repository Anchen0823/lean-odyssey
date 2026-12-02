import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 7
Title "矛盾前提的模型"
Introduction "证明 p 与非 p 的合取无法在任何赋值中取真。"

Statement (p : Formula) (v : ℕ → Bool) : (Formula.both p (.neg p)).eval v=false := by
  Hint "先检查 p 的真值，再求反。"
  Hint (hidden := true) "通过枚举两个可能值可直接核对。"
  cases h : p.eval v <;> simp [Formula.eval,h]

Conclusion "不能构造出满足这种前提的赋值。"
