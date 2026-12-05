import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 6
Title "具体分解中的重复因子"
Introduction "比较 84 的素因数表与不保留重复项的版本，检查丢失的倍数。\n\n相关练习：[从素因数表重建原数](../primefactors/5)。"

Statement : List.Perm [2, 2, 3, 7] (84 : ℕ).primeFactorsList ∧ ([2, 3, 7] : List ℕ).prod ≠ 84 := by
  Hint "84 = 4 × 21，其中素数 2 贡献了两次。输入 `constructor`。"
  Hint (hidden := true) "用素因数分解唯一性验证候选表及其乘积；删掉一个 2 后，实际乘积可以直接计算。"
  constructor
  ·
    Hint (strict := true) "这一步可用 `Nat.primeFactorsList_unique`。同一数的任意素数分解与规范表互为重排。输入 `apply Nat.primeFactorsList_unique (by decide)`。"
    apply Nat.primeFactorsList_unique (by decide)
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro p member`。"
    intro p member
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp only [List.mem_cons, List.not_mem_nil, or_false] at {member}`。"
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {member} with rfl | rfl | rfl | rfl <;> decide`。"
    rcases member with rfl | rfl | rfl | rfl <;> decide
  ·
    Hint (strict := true) "该命题可以判定，让 Lean 执行对应的判定程序。输入 `decide`。"
    decide

Conclusion "用集合代替带重复项的列表，不能从乘积恢复原数。"

/-- 同一数的任意素数分解与规范表互为重排。 -/
TheoremDoc Nat.primeFactorsList_unique as "Nat.primeFactorsList_unique" in "素因数与整除"

/-- 在有表头的列表中，一个成员等于表头或出现在表尾。 -/
TheoremDoc List.mem_cons as "List.mem_cons" in "素因数与整除"

/-- 空列表不含任何元素。 -/
TheoremDoc List.not_mem_nil as "List.not_mem_nil" in "素因数与整除"

/-- 删去析取右侧不可能成立的分支。 -/
TheoremDoc or_false as "or_false" in "素因数与整除"
NewTheorem Nat.primeFactorsList_unique List.mem_cons List.not_mem_nil or_false
