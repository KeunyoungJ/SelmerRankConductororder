import SelmerRank.TameReduction
import Mathlib.RingTheory.Valuation.LocalSubring

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

/-- Extend a valuation ring to an arbitrary field extension.
The local-ring factorization ensures the contraction is the original ring. -/
theorem exists_valuationSubring_extension {F L : Type} [Field F] [Field L] [Algebra F L]
    (O : ValuationSubring F) :
    ∃ A : ValuationSubring L, A.comap (algebraMap F L) = O := by
  let f : O →+* L := (algebraMap F L).comp O.toSubring.subtype
  obtain ⟨A,hA,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict A.toSubring hA
  let : IsLocalHom g := hlocal
  refine ⟨A,?_⟩
  apply ValuationSubring.ext
  intro x
  constructor
  · intro hx
    change algebraMap F L x ∈ A at hx
    rcases O.mem_or_inv_mem x with h|h
    · exact h
    · by_cases hx0 : x = 0
      · simp [hx0]
      · let y : O := ⟨x⁻¹,h⟩
        let z : A := ⟨algebraMap F L x,hx⟩
        have hmul : g y * z = 1 := by
          apply Subtype.ext
          change algebraMap F L x⁻¹ * algebraMap F L x = 1
          rw [← map_mul,inv_mul_cancel₀ hx0,map_one]
        have hunit : IsUnit (g y) := ⟨⟨g y,z,hmul,mul_comm z (g y) ▸ hmul⟩,rfl⟩
        have hy : IsUnit y := IsUnit.of_map g y hunit
        obtain ⟨u,hu⟩ := hy
        have he : ((u⁻¹ : Oˣ) : O).val = x := by
          have hh := congrArg (fun s : O => (s:F)) (u.inv_val)
          change ((u⁻¹ : Oˣ) : O).val * (u : O).val = 1 at hh
          rw [hu] at hh
          change ((u⁻¹ : Oˣ) : O).val * x⁻¹ = 1 at hh
          exact (eq_div_iff (inv_ne_zero hx0)).mpr hh |>.trans (by simp)
        rw [← he]
        exact ((u⁻¹ : Oˣ) : O).property
  · intro hx
    change algebraMap F L x ∈ A
    exact hA (⟨x,hx⟩ : O)

variable {K : Type} [Field K] [NumberField K]

theorem aboveCompletion_nonempty (v : FinitePrime K) : Nonempty (AboveCompletion v) :=
  ⟨let ⟨A,hA⟩ := Classical.indefiniteDescription _
      (exists_valuationSubring_extension (L := AlgebraicClosure (LocalField v))
        (Valued.v (R := LocalField v)).valuationSubring)
   ⟨A,hA⟩⟩

end SelmerRank
