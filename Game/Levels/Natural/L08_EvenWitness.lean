import Game.Metadata

World "Natural"
Level 8
Title "倍数带来了见证"
Introduction "王国的两座驿站以成对路标计数。原先有 n + n 个路标，再增加两个，仍能两两配对。\n\n目标不只是判断结果为偶数，还要求交出一个具体的 k，使 `n + n + 2 = k + k`。先选 k，再验证等式。"

Statement (n : Nat) : ∃ k : Nat, n + n + 2 = k + k := by
  Hint "从 n + n 增加两个，等价于让每一份都增加一个。见证应该选什么？"
  Hint (hidden := true) "可用 `exact ⟨n + 1, by omega⟩`。这同时给出了见证及它满足等式的证明。"
  exact ⟨n + 1, by omega⟩

Conclusion "你交出了 k = n + 1 这份见证，完成了王国的通行记录。归纳、算术和构造见证会在数论矿洞、递推和商余算法中再次出现。"

/-- 整数 Int 也写作 ℤ。在整数中探索倍数时，商也可以取负值。 -/
DefinitionDoc Int as "Int（整数）" in "自然数与整除"
NewDefinition Int
