import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 5
Title "对两种标记同时证明语义保持"
Introduction "编译器的几个小例子已通过核验，但工程师要证明它对任意输入公式都保持预期语义，而不仅仅是通过测试。\n\n正标记应保持原真值，负标记应得到其反面。结构归纳时必须让归纳假设适用于任意 sign，因为递归调用可能翻转当前标记。"

Statement (p : Formula) (v : ℕ → Bool) (sign : Bool) : (p.normalize sign).eval v = (if sign then !(p.eval v) else p.eval v) := by
  Hint "使用 `induction p generalizing sign with`，避免将归纳假设限制在某一种标记。"
  Hint (hidden := true) "对每个构造子再分类 sign，展开 normalize 与 eval，利用子树归纳假设及 `Bool.not_and`、`Bool.not_or`。"
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => cases sign <;> simp [Formula.normalize,Formula.eval,ih]
  | both p q ih jh => cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,Bool.not_and]
  | either p q ih jh => cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,Bool.not_or]

Conclusion "同时证明两种极性的正确性，使否定节点和德摩根分支都能复用归纳假设。这是一份关于所有输入的编译器语义保持证明。"

/-- 两种极性下的范式求值都符合原公式的语义。 -/
theorem OdysseyNorm.correct (p : Formula) (v : ℕ → Bool) (sign : Bool) : (p.normalize sign).eval v = (if sign then !(p.eval v) else p.eval v) :=
  MyGame.Normalization.level5 p v sign

/-- 两种极性下的范式求值都符合原公式的语义。 -/
TheoremDoc OdysseyNorm.correct as "OdysseyNorm.correct" in "程序与部分函数"

/-- 取反一个布尔合取等于对两个否定作析取。 -/
TheoremDoc Bool.not_and as "Bool.not_and" in "程序与部分函数"

/-- 取反一个布尔析取等于对两个否定作合取。 -/
TheoremDoc Bool.not_or as "Bool.not_or" in "程序与部分函数"
NewTheorem OdysseyNorm.correct Bool.not_and Bool.not_or
