import Game.Metadata

World "Natural"
Level 8
Title "倍数带来了见证"
Introduction "从一个偶数走两步，明确写出所得偶数的一半。\n\n一份存在性证明分成“选哪个数”和“这个数为什么可以”。例如 `⟨3, by rfl⟩` 可以证明 `∃ k : ℕ, k = 3`。逗号左边是见证，右边 `by` 后的策略只负责证明它的性质。\n\n相关练习：[两个相同的后继](../natural/7)。"

Statement (n : Nat) : ∃ k : Nat, n + n + 2 = k + k := by
  Hint "把见证从 n 调整为下一个自然数。"
  Hint (hidden := true) "先写下 ⟨n + 1, ?_⟩，再验证剩余等式。 输入 `exact ⟨n + 1, by omega⟩`。"
  exact ⟨n + 1, by omega⟩

Conclusion "存在性与算术整理可以分别解决。"

/-- 整数 Int 也写作 ℤ。在整数中探索倍数时，商也可以取负值。 -/
DefinitionDoc Int as "Int（整数）" in "自然数与整除"
NewDefinition Int
