import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 7
Title "矛盾前提的模型"
Introduction "一份档案要求同一条条例 p 与它的否定同时成立。档案员需要核验它是否在某种赋值下仍可能通过。\n\n无论 p 的求值是真还是假，p 与非 p 的布尔合取都为假。"

Statement (p : Formula) (v : ℕ → Bool) : (Formula.both p (.neg p)).eval v=false := by
  Hint "按 `p.eval v` 的两个可能值分类。"
  Hint (hidden := true) "`cases h : p.eval v <;> simp [Formula.eval,h]`。"
  cases h : p.eval v <;> simp [Formula.eval,h]

Conclusion "这条公式没有满足赋值。不可满足性关心的是不存在任何使整棵公式树为真的赋值。"
