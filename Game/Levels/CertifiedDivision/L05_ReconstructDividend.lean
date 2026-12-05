import Game.Levels.CertifiedDivision.L03_LiftCertificate
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 5
Title "商余数重建输入"
Introduction "证明除数乘返回的商再加返回的余数，总能还原输入。\n\n相关练习：[所有停机余量都合格](../certifieddivision/4)。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 := by
  Hint "把目标拆成基础与递归两种情况。输入 `induction n using Nat.strong_induction_on`。"
  Hint (hidden := true) "递归分支可调用之前的证书提升引理。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [divide]`。"
    rw [divide]
    Hint (strict := true) "分别检查当前条件表达式的各个分支。"
    Hint (strict := true) (hidden := true) "输入 `split`。"
    split
    ·
      Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
      simp
    ·
      Hint (strict := true) "这一步可用 `OdysseyDiv.lift`。把递归子问题中的重建等式提升到原输入。"
      Hint (strict := true) (hidden := true) "输入 `exact OdysseyDiv.lift {n} d _ _ (by omega) ({ih} ({n}-d) (by omega))`。"
      exact OdysseyDiv.lift n d _ _ (by omega) (ih (n-d) (by omega))

Conclusion "程序输出满足标准除法的重建方程。"

/-- 除数乘输出商加余数能够还原被除数。 -/
theorem OdysseyDiv.rebuild (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 :=
  MyGame.CertifiedDivision.level5 d hd n

/-- 除数乘输出商加余数能够还原被除数。 -/
TheoremDoc OdysseyDiv.rebuild as "OdysseyDiv.rebuild" in "商余与归纳"
NewTheorem OdysseyDiv.rebuild
