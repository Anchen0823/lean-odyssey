import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 5
Title "把两段预算化成区间"
Introduction "两座补给站共用总预算 T，第一站至少需要 a，第二站至少需要 b。令第一站的分配量为 x，那么另一站获得 T−x。\n\n调度员希望先消去未知分配量，得到只关于三个参数的可行条件。不要只证明必要性，还要在总预算足够时构造分配方案。"

Statement (T a b : ℝ) : (∃ x : ℝ, a≤x ∧ b≤T-x) ↔ a+b≤T := by
  Hint "正向拆开存在证明后，将 a≤x 与 b≤T−x 相加。"
  Hint (hidden := true) "反向可选 x=a，再利用总预算条件证明 b≤T−a。"
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro enough
    exact ⟨a,le_rfl,by linarith⟩

Conclusion "总预算足够恰好意味着 a+b≤T。正向将两条需求相加，反向选择第一站的最低分配量，便能恢复合法方案。"
