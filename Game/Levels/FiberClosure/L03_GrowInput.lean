import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 3
Title "放大输入集合保持包含"
Introduction "两份初始记录满足 s⊆t。绘图师希望比较它们在同一观测函数下的补全结果。\n\n属于 s 的见证也属于 t，而同一个观测等式无需改变。将这两份证据重新组合即可。"

Statement {α β : Type*} (f : α → β) (s t : Set α) (st : s ⊆ t) : fiberHull f s ⊆ fiberHull f t := by
  Hint "用 `rintro x ⟨y,hy,e⟩` 取出补全成员携带的原始见证。"
  Hint (hidden := true) "用 st 将 hy 转成 t 的成员证明，再提交 `⟨y,st hy,e⟩`。"
  rintro x ⟨y,hy,e⟩
  exact ⟨y,st hy,e⟩

Conclusion "补全具有单调性。初始信息覆盖的范围越大，补全后的范围也不会更小。"

/-- 原像保持输入集合的包含关系。 -/
TheoremDoc Set.preimage_mono as "Set.preimage_mono" in "集合与划分"

/-- 像保持源集合的包含关系。 -/
TheoremDoc Set.image_mono as "Set.image_mono" in "集合与划分"
NewTheorem Set.preimage_mono Set.image_mono
