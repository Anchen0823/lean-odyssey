import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 7
Title "一次遍历保存的两个数"
Introduction "递归规格可能重复计算相同的尾部问题。工程师改写了程序 `scores`，每次递归只返回一对收益：当前路径的最优值与去掉首位置后的最优值。\n\n本关要求证明这两个返回字段同时正确。若只归纳第一项，下一轮更新可能缺少第二项所携带的信息。"

Statement (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) := by
  Hint "对 xs 归纳，保持 `scores xs=(optimum xs,optimum xs.tail)` 这一完整的归纳假设。"
  Hint (hidden := true) "cons 分支用 `change` 展开 scores 的两个字段，改写 ih 后，再按尾部为空或非空分类。"
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (max (scores xs).1 (x+(scores xs).2),(scores xs).1)=_
    rw [ih]
    cases xs with
    | nil => simp [optimum]
    | cons y ys => rfl

Conclusion "一个成对的不变量使递归程序只需处理一次尾部，再利用两项已有结果计算当前状态。这里验证了返回值规格；实际运行复杂度还需要结合执行模型分析。"

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
theorem OdysseyDP.pair (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) :=
  MyGame.PathOptimization.level7 xs

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
TheoremDoc OdysseyDP.pair as "OdysseyDP.pair" in "路径规划"
NewTheorem OdysseyDP.pair

/-- 一次递归返回当前及尾路径的两项最佳得分。 -/
DefinitionDoc OdysseyPath.scores as "OdysseyPath.scores" in "路径选择与动态规划"
NewDefinition OdysseyPath.scores
