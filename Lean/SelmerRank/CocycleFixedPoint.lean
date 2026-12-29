import SelmerRank.SmallOrderTorsor

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}

theorem cocycleClass_zero_of_fixed (c : TorsionCocycle W m) (P : GeometricTorsion W m)
    (h : ∀ σ, cocycleAction c σ P=P) : cocycleClass c=0 := by
  refine (cocycleClass_eq_zero c).mpr ⟨-P.val,by simp [P.property],?_⟩
  intro σ
  have he := congrArg Subtype.val (h σ)
  change c.val σ+galoisPointMap W σ P.val=P.val at he
  rw [coboundary,map_neg]
  calc
    _ = (c.val σ+galoisPointMap W σ P.val)-galoisPointMap W σ P.val := by abel
    _ = _ := by rw [he]; abel

theorem cocycleClass_zero_iff_fixed (c : TorsionCocycle W m) :
    cocycleClass c=0 ↔ ∃ P : GeometricTorsion W m, ∀ σ, cocycleAction c σ P=P := by
  exact ⟨cocycleAction_fixed_of_zero c,fun ⟨P,hP⟩=>cocycleClass_zero_of_fixed c P hP⟩

end SelmerRank
