import Mathlib.Data.Set.Image

namespace OdysseySets

/-- 包含 s 并补全每个纤维的集合，定义为像在同一映射下的原像。 -/
def fiberHull {α β : Type*} (f : α → β) (s : Set α) : Set α := f ⁻¹' (f '' s)

end OdysseySets
