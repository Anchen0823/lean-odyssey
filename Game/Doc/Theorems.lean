import GameApi

/-- 从一个矛盾可以得到任意命题。 -/
TheoremDoc False.elim as "False.elim" in "逻辑与等式"

/-- 任意实数的平方非负。将底数作为参数。 -/
TheoremDoc sq_nonneg as "sq_nonneg" in "序与不等式"

/-- 平方为零恰好意味着底数为零。 -/
TheoremDoc sq_eq_zero_iff as "sq_eq_zero_iff" in "序与不等式"

/-- 差为零，当且仅当两数相等。 -/
TheoremDoc sub_eq_zero as "sub_eq_zero" in "序与不等式"

/-- 一个元素属于插入后的集合，当且仅当它等于新元素或原本已属于集合。 -/
TheoremDoc Finset.mem_insert as "Finset.mem_insert" in "有限集合"

/-- 删除后的成员既要与被删元素不同，又要原本属于集合。 -/
TheoremDoc Finset.mem_erase as "Finset.mem_erase" in "有限集合"
