import Game.Metadata
import Lean

World "Quantifiers"
Level 5
Title "存在量词与析取"
Introduction "一条求援消息说，至少有一艘船缺水或缺食物。调度员想知道，这与「有船缺水，或者有船缺食物」是否等价。\n\n存在见证只需要满足析取中的一项。拆开见证后，确定它属于哪一支；反方向也要根据已有的分支构造原来的析取。"

Statement (α : Type) (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  Hint "正向先引入存在假设，再用 `rcases` 取出见证并对析取分情况。逆向先对外层析取分情况。"
  Hint (hidden := true) "正向可用 `rcases h with ⟨x, hp | hq⟩`。逆向每支取出 x 及性质，用 `Or.inl` 或 `Or.inr` 构造内部析取。"
  constructor
  · intro h
    rcases h with ⟨x, hp | hq⟩
    · left
      exact ⟨x, hp⟩
    · right
      exact ⟨x, hq⟩
  · intro h
    rcases h with ⟨x, hp⟩ | ⟨x, hq⟩
    · exact ⟨x, Or.inl hp⟩
    · exact ⟨x, Or.inr hq⟩

Conclusion "存在量词可以与析取互相拆分，因为只需要一个分支的一个见证。整个证明没有要求同一艘船同时满足 P 和 Q。"
