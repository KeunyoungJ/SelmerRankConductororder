import SelmerRank.HigherPfaffianUnitRational
import SelmerRank.HigherPfaffianUnitValuation

/-! Local solubility of every integral Pfaffian model with unit discriminant
at a place away from 2 and 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField IsLocalRing IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField Pointwise
namespace SelmerRank.HigherRecord
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra unit_extension

theorem five_unit_point_direct (K : Type) [Field K] [NumberField K] : FiveUnitPoint K := by
  intro v hv x hx
  have h : (6:𝓞 K) ∉ v.asIdeal := by simpa using hv
  have h₂ : IsUnit (2:(LocalIntegers v)) := by
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change localValuation v ((LocalIntegers v).subtype 2) = 1
    rw [map_ofNat]
    exact (localTame_constants v h).1
  have h₃ : IsUnit (3:(LocalIntegers v)) := by
    apply (isUnit_pow_iff (n:=3) (by decide)).mp
    rw [show (3:(LocalIntegers v))^3 = 27 by norm_num]
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change localValuation v ((LocalIntegers v).subtype 27) = 1
    rw [map_ofNat]
    exact (localTame_constants v h).2.2
  let w := NormedField.valuation (K:=AlgebraicClosure (LocalField v))
  let A := w.valuationSubring
  let : Algebra (LocalIntegers v) A := Valuation.HasExtension.instAlgebra_valuationSubring (Valued.v (R:=(LocalField v))) w
  let : Algebra (ResidueField (LocalIntegers v)) (ResidueField A) :=
    inferInstanceAs (Algebra (ResidueField (Valued.v (R:=(LocalField v))).valuationSubring) (ResidueField A))
  let : IsAlgClosure (ResidueField (LocalIntegers v)) (ResidueField A) := unit_residue_closure v
  let : Fintype (ResidueField (LocalIntegers v)) := Fintype.ofFinite _
  obtain ⟨τ,ht⟩ := unit_frobenius_lift v
  obtain ⟨u,hu,hp⟩ := unit_descent A (R:=(LocalIntegers v)) (fun _ => rfl) τ ht x h₂ h₃ hx
  exact unit_lift_residue v x hv hx u hu hp

theorem five_local_point_direct (K : Type) [Field K] [NumberField K] : FiveLocalPoint K :=
  five_local_point_of_unit (five_unit_point_direct K)

end SelmerRank.HigherRecord
