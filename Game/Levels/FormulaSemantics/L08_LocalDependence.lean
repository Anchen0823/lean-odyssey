import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 8
Title "挑战：求值只依赖出现过的变量"
Introduction "档案员收到两份不同的赋值表，但它们在当前公式实际使用的全部编号处一致。他希望确认其他编号的差异不会影响求值。\n\n`p.occurs i` 表示编号 i 出现在公式 p 中。这是独立挑战，请证明两份赋值对整棵树的求值相同。"

Statement (p : Formula) (v w : ℕ → Bool) (agree : ∀ i, p.occurs i → v i=w i) : p.eval v=p.eval w := by
  induction p with
  | atom i => exact agree i rfl
  | neg p ih => exact congrArg Bool.not (ih agree)
  | both p q ih jh => exact congrArg₂ Bool.and (ih (fun i h => agree i (Or.inl h))) (jh (fun i h => agree i (Or.inr h)))
  | either p q ih jh => exact congrArg₂ Bool.or (ih (fun i h => agree i (Or.inl h))) (jh (fun i h => agree i (Or.inr h)))

Conclusion "公式的每个节点只使用其子树或原子编号的信息。结构归纳能够将局部一致性传递到根节点；未出现的变量无需比较。"

/-- 给定编号是否在公式的某个原子处出现。 -/
DefinitionDoc OdysseyLogic.Formula.occurs as "OdysseyLogic.Formula.occurs" in "逻辑与等式"
NewDefinition OdysseyLogic.Formula.occurs

/-- 对二元运算的两个输入同时使用相等证据。 -/
TheoremDoc congrArg₂ as "congrArg₂" in "逻辑与等式"
NewTheorem congrArg₂
