import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 5
Title "对两种标记同时证明语义保持"
Introduction "对任意公式及标记，证明输出的真值是原公式真值或它的否定，取决于标记。\n\n相关练习：[互补文字无法同时满足](../normalization/4)。"

Statement (p : Formula) (v : ℕ → Bool) (sign : Bool) : (p.normalize sign).eval v = (if sign then !(p.eval v) else p.eval v) := by
  Hint "按公式结构归纳，先泛化标记，使归纳假设同时覆盖两个分支。输入 `induction p generalizing sign`。"
  Hint (hidden := true) "在每个二元节点对标记分情况，负标记进入德摩根律。"
  induction p generalizing sign with
  | atom i =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases sign <;> rfl`。"
    cases sign <;> rfl
  | neg p ih =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases sign <;> simp [Formula.normalize,Formula.eval,{ih}]`。"
    cases sign <;> simp [Formula.normalize,Formula.eval,ih]
  | both p q ih jh =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,{ih},{jh},Bool.not_and]`。"
    cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,Bool.not_and]
  | either p q ih jh =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,{ih},{jh},Bool.not_or]`。"
    cases sign <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,Bool.not_or]

Conclusion "同一归纳命题涵盖了编译正公式与编译否定公式两种用法。"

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
