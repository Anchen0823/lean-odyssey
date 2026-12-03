import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 8
Title "挑战：求值只依赖出现过的变量"
Introduction "两份赋值在公式出现的全部原子处相同。证明它们给整棵公式树相同的真值。"

Statement (p : Formula) (v w : ℕ → Bool) (agree : ∀ i, p.occurs i → v i=w i) : p.eval v=p.eval w := by
  induction p with
  | atom i => exact agree i rfl
  | neg p ih => exact congrArg Bool.not (ih agree)
  | both p q ih jh => exact congrArg₂ Bool.and (ih (fun i h => agree i (Or.inl h))) (jh (fun i h => agree i (Or.inr h)))
  | either p q ih jh => exact congrArg₂ Bool.or (ih (fun i h => agree i (Or.inl h))) (jh (fun i h => agree i (Or.inr h)))

Conclusion "未出现的变量无论怎样取值，都不会干扰当前公式。"

/-- 给定编号是否在公式的某个原子处出现。 -/
DefinitionDoc OdysseyLogic.Formula.occurs as "OdysseyLogic.Formula.occurs" in "逻辑与等式"
NewDefinition OdysseyLogic.Formula.occurs

/-- 对二元运算的两个输入同时使用相等证据。 -/
TheoremDoc congrArg₂ as "congrArg₂" in "逻辑与等式"
NewTheorem congrArg₂
