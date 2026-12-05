import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 1
Title "把数代入一次多项式"
Introduction "测量站的一份公式以多项式形式保存。工程师需要把整数 x 代入一次多项式，恢复实际读数。\n\n`C a` 将整数 a 嵌入常数多项式，`X` 是不定元。`.eval x` 才是真正把 X 换成 x 的求值操作。不要将多项式中的 X 与题面中的 x 混淆。"

Statement (a b x : ℤ) : (C a * X + C b).eval x = a*x+b := by
  Hint "逐层阅读表达式：外层是加法，第一项是常数多项式与 X 的乘积。代入 x 后各项是什么？"
  Hint (hidden := true) "尝试 `simp`，让求值规则依次化简。"
  simp

Conclusion "求值前的对象属于多项式环，求值后的对象属于整数环。`simp` 能使用加、乘、常数与不定元的求值规则将两者连接。"

/-- Polynomial.eval 把不定元替换为系数环中的一个元素。 -/
DefinitionDoc Polynomial.eval as "Polynomial.eval" in "多项式与插值"

/-- 表示系数环上的不定元。 -/
DefinitionDoc Polynomial.X as "Polynomial.X" in "多项式与插值"

/-- 把一个系数嵌入为常数多项式。 -/
DefinitionDoc Polynomial.C as "Polynomial.C" in "多项式与插值"

/-- 不定元的求值给出代入的数。 -/
TheoremDoc Polynomial.eval_X as "Polynomial.eval_X" in "多项式"

/-- 常数多项式的求值仍是该常数。 -/
TheoremDoc Polynomial.eval_C as "Polynomial.eval_C" in "多项式"
NewDefinition Polynomial.eval Polynomial.X Polynomial.C
NewTheorem Polynomial.eval_X Polynomial.eval_C
