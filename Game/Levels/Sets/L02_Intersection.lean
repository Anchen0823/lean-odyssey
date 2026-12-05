import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 2
Title "同时属于两个集合"
Introduction "两张海图分别标记了避风区 s 与可通航区 t。编号 x 同时满足两张图的要求，因此也应属于共同区域。\n\n`∩` 表示交集。证明 `x ∈ s ∩ t` 就是同时证明 `x ∈ s` 和 `x ∈ t`，与逻辑之森的合取证明一样。"

Statement (s t : Set ℕ) (x : ℕ) (hs : x ∈ s) (ht : x ∈ t) : x ∈ s ∩ t := by
  Hint "目标按定义是一个合取。两份所需的成员证明都在上下文里。"
  Hint (hidden := true) "直接输入 `exact ⟨hs, ht⟩`，或者先用 `constructor` 再分别提供证明。"
  exact ⟨hs, ht⟩

Conclusion "共同区域核验完成。用 `⟨hs, ht⟩` 可以构造交集成员证明；反过来，已有的交集成员证明也可以通过 `.1`、`.2` 拆成两份。"
