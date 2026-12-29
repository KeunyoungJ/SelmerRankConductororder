import SelmerRank.ActualTwistCells
import SelmerRank.PositiveSignCylinders

set_option autoImplicit false
noncomputable section
open NumberField Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem squareClass_sq (d : SquareClasses K) : d^2 = 1 := by
  obtain ⟨u,rfl⟩ := (QuotientGroup.mk'_surjective (squares K)) d
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

omit [NumberField K] in
def twoTwistGroup (d : SquareClasses K) : FiniteTwistGroup K := by
  have hd : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,squareClass_sq d⟩
  have hf : (Subgroup.zpowers d : Set (SquareClasses K)).Finite :=
    ((Finset.range (orderOf d)).image (d^·)).finite_toSet.subset
      (fun x hx => hd.mem_zpowers_iff_mem_range_orderOf.mp hx)
  exact ⟨Subgroup.zpowers d,hf.to_subtype⟩

omit [NumberField K] in
theorem twoTwistGroup_generator (d : SquareClasses K) : d ∈ (twoTwistGroup d).val :=
  Subgroup.mem_zpowers d

omit [NumberField K] in
theorem squareClassRepresentative_one_square :
    ∃ u : Kˣ, squareClassRepresentative (1 : SquareClasses K) = u^2 := by
  have h := squareClassRepresentative_spec (1:SquareClasses K)
  obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff _).mp h
  exact ⟨u,hu.symm⟩

theorem normBit_split {F : Type} [Field F] (u a : Fˣ) (h₂ : (2:F) ≠ 0) :
    normBit (u^2) a = 0 := by
  apply (normBit_eq_zero _ _).mpr
  refine ⟨((a:F)+1)/2,(1-(a:F))/(2*(u:F)),?_⟩
  push_cast
  field_simp [h₂,u.ne_zero]
  ring

theorem finiteHilbert_square_left (v : FinitePrime K) (u a : Kˣ) :
    finiteHilbertBit v (u^2) a = 0 := by
  rw [finiteHilbertBit,map_pow]
  exact normBit_split _ _ (by
    rw [← map_ofNat (algebraMap K (LocalField v)) 2]
    exact (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (by norm_num))

theorem ramifiedPlaces_square (H : HilbertInput K) (u : Kˣ) :
    ramifiedPlaces H (u^2) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨a,_,ha⟩ := (mem_ramifiedPlaces H _ v).mp hv
  apply ha
  rw [map_pow]
  exact normBit_split _ _ (by
    rw [← map_ofNat (algebraMap K (LocalField v)) 2]
    exact (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (by norm_num))

theorem archSignBit_square (u : Kˣ) (s : RealPlaces K → Bool) :
    archSignBit (u^2) s = 0 := by
  unfold archSignBit
  apply Finset.sum_eq_zero
  intro v _
  rw [Units.val_pow_eq_pow_val,map_pow]
  exact ite_eq_right (fun h => not_lt_of_ge (sq_nonneg _) h.1)

theorem recordCost_identity (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (b : RamifiedTestRecord H Γ) (d : Γ.val) (hd : d.val = 1) :
    recordCost H Γ b d = 1 := by
  obtain ⟨u,hu⟩ := squareClassRepresentative_one_square (K:=K)
  have he : (ramifiedPlaces H (squareClassRepresentative d.val)) = ∅ := by rw [hd,hu,ramifiedPlaces_square]
  let := (show IsEmpty (ramifiedPlaces H (squareClassRepresentative d.val)) from
    ⟨fun v => by
      have hh : v.val ∈ ramifiedPlaces H (squareClassRepresentative d.val) := v.property
      exact Finset.notMem_empty v.val (he ▸ hh)⟩)
  unfold recordCost
  exact Finset.prod_of_isEmpty _

theorem recordRatioBit_identity (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ) (s : RealPlaces K → Bool)
    (d : Γ.val) (hd : d.val = 1) :
    recordRatioBit H Γ a b s d = 0 := by
  obtain ⟨u,hu⟩ := squareClassRepresentative_one_square (K:=K)
  have hrep : squareClassRepresentative d.val = u^2 := hd ▸ hu
  have he : ramifiedPlaces H (squareClassRepresentative d.val) = ∅ := by rw [hrep,ramifiedPlaces_square]
  have hsum : (∑ v : ramifiedPlaces H (squareClassRepresentative d.val), rootDatumRatio (b d v)) = 0 := by
    let := (show IsEmpty (ramifiedPlaces H (squareClassRepresentative d.val)) from
      ⟨fun v => by
        have hh : v.val ∈ ramifiedPlaces H (squareClassRepresentative d.val) := v.property
        exact Finset.notMem_empty v.val (he ▸ hh)⟩)
    exact Finset.sum_of_isEmpty _
  unfold recordRatioBit
  dsimp only
  rw [hsum,hrep,archSignBit_square,add_zero,ramifiedPlaces_square]
  simp [finiteHilbert_square_left]

theorem representative_odd_uniformizer (v : FinitePrime K) :
    ¬ (2:ℤ) ∣ ordPrime K v (squareClassRepresentative (squareClass (globalUniformizer v))) := by
  let d := squareClassRepresentative (squareClass (globalUniformizer v))
  have he : squareClass d = squareClass (globalUniformizer v) := squareClassRepresentative_spec _
  have hh : d*(globalUniformizer v)⁻¹ ∈ squares K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change squareClass (d*(globalUniformizer v)⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨u,hu⟩ := hh
  have hdu : d = u^2 * globalUniformizer v := by
    change u^2 = d*(globalUniformizer v)⁻¹ at hu
    rw [hu,mul_assoc,inv_mul_cancel,mul_one]
  change ¬ (2:ℤ) ∣ ordPrime K v d
  rw [hdu,ordPrime_mul,← zpow_natCast,ordPrime_zpow,globalUniformizer_order]
  push_cast
  omega

end SelmerRank
