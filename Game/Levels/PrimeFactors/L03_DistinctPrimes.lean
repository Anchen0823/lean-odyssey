import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 3
Title "不同素数没有非平凡公因子"
Introduction "将互素性改写为不整除，再用素数之间的整除判据排除相等。\n\n相关练习：[素数从乘积追到一个因子](../primefactors/2)。"

Statement (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q := by
  Hint "若 p 整除素数 q，则 p = 1 或 p = q，都与前提冲突。输入 `apply hp.coprime_iff_not_dvd.mpr`。"
  Hint (hidden := true) "hp.ne_one 排除第一种情况，hne 排除第二种。"
  apply hp.coprime_iff_not_dvd.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hd`。"
  intro hd
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases (Nat.dvd_prime hq).mp {hd} with hone | same`。"
  rcases (Nat.dvd_prime hq).mp hd with hone | same
  ·
    Hint (strict := true) "从 `hp.ne_one` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hp.ne_one {hone}`。"
    exact hp.ne_one hone
  ·
    Hint (strict := true) "从 `hne` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hne {same}`。"
    exact hne same

Conclusion "后面讨论素因数表时，可以分别追踪不同的素数。"

/-- 对一个素数，互素等价于它不整除另一个数。 -/
TheoremDoc Nat.Prime.coprime_iff_not_dvd as "Nat.Prime.coprime_iff_not_dvd" in "素因数与整除"
NewTheorem Nat.Prime.coprime_iff_not_dvd
