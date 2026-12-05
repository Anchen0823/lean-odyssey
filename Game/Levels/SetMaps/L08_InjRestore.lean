import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 8
Title "单射恢复输入集合"
Introduction "这次档案员先把起始清单 s 送到终点，再查询所有能到达这些终点的起始编号。他希望还原原清单，而不误收其他编号。\n\n已知 f 单射。关键是：如果当前输入 x 与某个原清单成员 z 的函数值相同，那么 x 和 z 必须相同。"

Statement (f : Nat → Int) (hf : Function.Injective f) (s : Set Nat) : f ⁻¹' (f '' s) = s := by
  Hint "用外延性。正向把像集证明拆成来源 z、hz 及等式 he；反向直接用当前 x 作见证。"
  Hint (hidden := true) "从 `hf he` 得到 z = x 后，用 `(hf he) ▸ hz` 把 z ∈ s 的证明运输成 x ∈ s 的证明。"
  ext x
  constructor
  · intro h
    rcases h with ⟨z, hz, he⟩
    exact (hf he) ▸ hz
  · intro hx
    exact ⟨x, hx, rfl⟩

Conclusion "单射保证像再取原像能恢复输入集合。如果不同输入可以产生相同输出，往返就可能把原来不属于 s 的元素也纳入。"
