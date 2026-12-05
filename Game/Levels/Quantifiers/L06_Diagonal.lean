import Game.Metadata
import Lean

World "Quantifiers"
Level 6
Title "与所有自然数相等的数"
Introduction "档案员看到一个荒唐的编号声明：存在一个自然数 n，它与任何自然数都相等。林舟让你找出一个必然能驳倒它的编号。\n\n不用提前选一个固定反例。先取出假设中的候选 n，再选择一个依赖它的自然数。`specialize` 可以把全称假设应用于你选出的对象。"

Statement : ¬ ∃ n : Nat, ∀ m : Nat, n = m := by
  Hint "引入否定中的存在假设，用 `rcases` 取出 n 和关于任意 m 的等式。"
  Hint (hidden := true) "若全称假设名为 hn，`specialize hn (n + 1)` 会得到 n = n + 1，再用自然数算术排除它。"
  intro h
  rcases h with ⟨n, hn⟩
  specialize hn (n + 1)
  omega

Conclusion "选择 n + 1 总能产生矛盾。反例不一定要在证明开始前固定；它可以依赖从存在假设中取出的对象。"

/-- 将全称假设应用到指定参数，用得到的特例替换原假设。 -/
TacticDoc specialize
NewTactic specialize
