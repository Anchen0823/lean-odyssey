import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 6
Title "具体分解中的重复因子"
Introduction "档案员为 84 写下两份记录：一份是 [2, 2, 3, 7]，另一份为了省空间，只留下 [2, 3, 7]。请核验第一份是正确的素因数分解，而第二份不能恢复原数。\n\n`List.Perm` 表示两个列表只相差排列，保留所有重复项。先证明候选列表中的每项都是素数且乘积为 84，再核验简化记录的乘积。"

Statement : List.Perm [2, 2, 3, 7] (84 : ℕ).primeFactorsList ∧ ([2, 3, 7] : List ℕ).prod ≠ 84 := by
  Hint "先拆开合取。第一支用 `Nat.primeFactorsList_unique`，分别处理候选乘积与列表成员的素性。"
  Hint (hidden := true) "对列表成员条件用 `simp only [List.mem_cons, List.not_mem_nil, or_false] at member` 展开，再逐个讨论 2、2、3、7；具体素性及第二支可用 `decide` 核验。"
  constructor
  · apply Nat.primeFactorsList_unique (by decide)
    intro p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  · decide

Conclusion "84 包含两个因子 2。删去重复项后乘积变为 42，信息就丢失了。集合与列表的区别在这里不是表示细节，而是数学内容。"

/-- 同一数的任意素数分解与规范表互为重排。 -/
TheoremDoc Nat.primeFactorsList_unique as "Nat.primeFactorsList_unique" in "素因数与整除"

/-- 在有表头的列表中，一个成员等于表头或出现在表尾。 -/
TheoremDoc List.mem_cons as "List.mem_cons" in "素因数与整除"

/-- 空列表不含任何元素。 -/
TheoremDoc List.not_mem_nil as "List.not_mem_nil" in "素因数与整除"

/-- 删去析取右侧不可能成立的分支。 -/
TheoremDoc or_false as "or_false" in "素因数与整除"
NewTheorem Nat.primeFactorsList_unique List.mem_cons List.not_mem_nil or_false
