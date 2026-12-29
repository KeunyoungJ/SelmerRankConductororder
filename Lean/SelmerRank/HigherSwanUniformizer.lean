import SelmerRank.HigherSwanDVR
import SelmerRank.HigherSwanGroup

/-! At an inertia element, its displacement on a uniformizer detects the full
lower ramification filtration. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open IsLocalRing Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] [IsLocalRing A] [Fintype (ResidueField A)]
local notation "J" => IsLocalRing.maximalIdeal A
local notation "q" => Fintype.card (ResidueField A)
local notation "φ" => IsLocalRing.residue A

theorem lower_residue_power {k : ℕ} (hk : 0 < k) (x y : A)
    (h : x-y ∈ (J)^k) : x^q-y^q ∈ (J)^(k+1) := by
  have he : φ x = φ y := by
    rw [←sub_eq_zero,←map_sub,residue_eq_zero_iff]
    exact Ideal.pow_le_self hk.ne' h
  have hz : (∑ i ∈ Finset.range q, x^i*y^(q-1-i)) ∈ J := by
    rw [←residue_eq_zero_iff,map_sum]
    have h₁ (i : ℕ) (hi : i ∈ Finset.range q) :
        φ (x^i*y^(q-1-i)) = (φ y)^(q-1) := by
      rw [map_mul,map_pow,map_pow,he,←pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl h₁,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Nat.cast_card_eq_zero,zero_mul]
  rw [←geom_sum₂_mul,pow_succ]
  rw [mul_comm _ (x-y)]
  exact Ideal.mul_mem_mul h hz

theorem lower_residue_decompose (π : A) (hπ : J = Ideal.span {π}) (x : A) :
    ∃ b : A, x = x^q + π*b := by
  have h : x-x^q ∈ J := by
    rw [←residue_eq_zero_iff,map_sub,map_pow,FiniteField.pow_card,sub_self]
  rw [hπ,Ideal.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by rw [←hb]; abel⟩

theorem lower_uniformizer_test (σ : A →+* A) (π : A) (hπ : J = Ideal.span {π})
    (h : ∀ x, σ x - x ∈ J) (m : ℕ) (hm : σ π - π ∈ (J)^(m+1)) :
    ∀ x, σ x - x ∈ (J)^(m+1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hu := ih (Ideal.pow_le_pow_right (Nat.le_succ _) hm)
    intro x
    obtain ⟨b,hb⟩ := lower_residue_decompose π hπ x
    have hp : π ∈ J := by rw [hπ]; exact Ideal.subset_span (Set.mem_singleton _)
    have e := lower_residue_power (Nat.succ_pos m) _ _ (hu x)
    rw [show σ x-x = σ x^q-x^q+(σ π-π)*σ b+(σ b-b)*π by
      have he := congrArg σ hb
      rw [map_add,map_mul,map_pow] at he
      linear_combination he-hb]
    exact Ideal.add_mem _ (Ideal.add_mem _ e (Ideal.mul_mem_right _ _ hm))
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (hu b) hp)


end SelmerRank.HigherRecord

open NumberField WeierstrassCurve
open scoped NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
local notation "F" => LocalField v
local notation "O" => LocalIntegers v
local notation "B" => localExtensionIntegers v L
local notation "I" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))

theorem swan_finite_residue [FiniteDimensional F L] :
    letI : IsLocalRing B := swan_local_ring v L
    Finite (ResidueField B) := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let R := integralClosure O L
  let : IsLocalRing R := swan_local_ring v L
  let : Module.Finite O R := IsIntegralClosure.finite O F L R
  let : FaithfulSMul O R := (faithfulSMul_iff_algebraMap_injective O R).mpr (fun a b e =>
    Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e)))
  let : Algebra.IsIntegral O R := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
  let : IsLocalHom (algebraMap O R) := Algebra.IsIntegral.isLocalHom O R
  exact IsLocalRing.ResidueField.finite_of_finite (R:=O) (S:=R) inferInstance

theorem swan_uniformizer_test [FiniteDimensional F L] (π : B) (hπ : I = Ideal.span {π})
    (σ : L ≃ₐ[F] L) (hσ : σ ∈ localLowerGroup v L 0) (m : ℕ) :
    σ ∈ localLowerGroup v L m ↔ localIntegralMap v L σ π - π ∈ (I)^(m+1) := by
  rw [local_lower_iff] at hσ ⊢
  refine ⟨fun h => h π,?_⟩
  let : IsLocalRing B := swan_local_ring v L
  let : Finite (ResidueField B) := swan_finite_residue v L
  let : Fintype (ResidueField B) := Fintype.ofFinite _
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hσ hπ ⊢
  exact lower_uniformizer_test _ _ hπ (by simpa using hσ) m


theorem swan_division_normal (W : WeierstrassCurve F) : Normal F (localDivisionField v W) := by
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rw [localDivisionField,IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨z,⟨x,y,h,hp,hz⟩,rfl⟩
  apply IntermediateField.subset_adjoin
  let g := Affine.Point.map (W':=W.toAffine) σ.toAlgHom
  refine ⟨σ x,σ y,(W.toAffine.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h,?_,
    hz.imp (congrArg σ) (congrArg σ)⟩
  exact (map_nsmul g (auxiliaryPrime v) (.some x y h)).symm.trans ((congrArg g hp).trans (map_zero g))

end SelmerRank.HigherRecord
