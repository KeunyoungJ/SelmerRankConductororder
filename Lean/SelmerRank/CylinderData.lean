import SelmerRank.CellLocalPrecision

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

structure LocalCylinderData (S : Finset (FinitePrime K)) where
  precision : S → ℕ
  region : ∀ v : S, Set (LocalIntegers v.val × LocalIntegers v.val)
  stable : ∀ (v : S) (p q : LocalIntegers v.val × LocalIntegers v.val),
    localPairCongruent v.val (precision v) p q → (p ∈ region v ↔ q ∈ region v)

def cylinderResidues {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (v : S) : Finset (LocalResiduePair v.val (C.precision v)) := by
  let := localResidueQuotient_finite v.val (C.precision v)
  exact (Set.toFinite (localPairResidue v.val (C.precision v) '' C.region v)).toFinset

theorem cylinderResidues_preimage {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (v : S) :
    localPairResidue v.val (C.precision v) ⁻¹' ↑(cylinderResidues C v) = C.region v := by
  ext p
  change localPairResidue v.val (C.precision v) p ∈ cylinderResidues C v ↔ _
  rw [cylinderResidues,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (C.stable v p q ((localPairCongruent_iff _ _ _ _).mpr he.symm)).mpr hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem cylinderResidues_card {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (v : S) :
    ((cylinderResidues C v).card:ℝ) =
      primeNorm v.val^(2*C.precision v)*(localPairHaar v.val).real (C.region v) := by
  have h := localPairResidue_preimage_mass v.val (C.precision v) (cylinderResidues C v)
  rw [cylinderResidues_preimage] at h
  exact (eq_div_iff (pow_ne_zero _ (primeNorm_pos v.val).ne')).mp h |>.symm.trans (mul_comm _ _)

def cylinderOrder {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (v : FinitePrime K) : ℕ :=
  if hv : v ∈ S then C.precision ⟨v,hv⟩ else 0

theorem cylinderOrder_cofinite {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :
    ∀ᶠ v in cofinite, cylinderOrder C v = 0 := by
  filter_upwards [(eventually_cofinite.mpr (by convert S.finite_toSet using 1; ext v; simp) :
    ∀ᶠ v in cofinite, v ∉ S)] with v hv
  simp [cylinderOrder,hv]

def cylinderModulus {S : Finset (FinitePrime K)} (C : LocalCylinderData S) : IntegralContent K :=
  integralIdealOfOrders (cylinderOrder C) (cylinderOrder_cofinite C)

theorem cylinderModulus_norm {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :
    excessNorm (cylinderModulus C) = ∏ v : S, primeNorm v.val^(C.precision v) := by
  unfold excessNorm cylinderModulus integralIdealOfOrders
  rw [idealOfOrders_norm _ (cylinderOrder_cofinite C),
    orderProduct_eq_prod _ S (by intro v hv; simp [cylinderOrder,hv]),← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro v _
  simp [cylinderOrder,v.property,zpow_natCast]

abbrev CylinderTuple {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :=
  ∀ v : S, LocalResiduePair v.val (C.precision v)

def cylinderTuples {S : Finset (FinitePrime K)} (C : LocalCylinderData S) : Finset (CylinderTuple C) :=
  (Finset.pi Finset.univ (fun v : S => cylinderResidues C v)).map
    ⟨fun f v => f v (Finset.mem_univ v),fun f g h => by funext v hv; exact congrFun h v⟩

theorem mem_cylinderTuples {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (r : CylinderTuple C) :
    r ∈ cylinderTuples C ↔ ∀ v : S, r v ∈ cylinderResidues C v := by
  unfold cylinderTuples
  constructor
  · rintro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp h
    exact fun v => Finset.mem_pi.mp hf v (Finset.mem_univ v)
  · intro h
    exact Finset.mem_map.mpr ⟨fun v _ => r v,Finset.mem_pi.mpr (fun v _ => h v),rfl⟩

def cylinderMass {S : Finset (FinitePrime K)} (C : LocalCylinderData S) : ℝ :=
  ∏ v : S, (localPairHaar v.val).real (C.region v)

theorem cylinderMass_nonneg {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :
    0 ≤ cylinderMass C := Finset.prod_nonneg fun _ _ => measureReal_nonneg

theorem cylinderMass_le_one {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :
    cylinderMass C ≤ 1 := by
  unfold cylinderMass
  rw [← show (∏ _ : S,(1:ℝ)) = 1 by simp]
  apply Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
  intro v _
  exact (measureReal_mono (μ := localPairHaar v.val) (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

theorem cylinderTuples_card {S : Finset (FinitePrime K)} (C : LocalCylinderData S) :
    ((cylinderTuples C).card:ℝ) = (excessNorm (cylinderModulus C))^2*cylinderMass C := by
  rw [cylinderTuples,Finset.card_map,Finset.card_pi,Nat.cast_prod]
  simp_rw [cylinderResidues_card]
  rw [cylinderModulus_norm,Finset.prod_mul_distrib,← Finset.prod_pow,cylinderMass]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [← pow_mul,mul_comm]

theorem cylinderTuples_test {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (p : CoefficientPair a) :
    coefficientResidueTuple a S C.precision p ∈ cylinderTuples C ↔
      ∀ v : S, coefficientLocalPair a v.val p ∈ C.region v := by
  rw [mem_cylinderTuples]
  apply forall_congr'
  intro v
  change coefficientLocalPair a v.val p ∈ localPairResidue v.val (C.precision v) ⁻¹'
    ↑(cylinderResidues C v) ↔ _
  rw [cylinderResidues_preimage]

def cellCylinder {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) : LocalCylinderData S where
  precision := fun v => (cellLocalEvent_uniform R H hR Γ i.1 i.2.1 v.val).choose
  region := fun v => cellLocalEvent R H Γ i.1 i.2.1 v.val
  stable := fun v => (cellLocalEvent_uniform R H hR Γ i.1 i.2.1 v.val).choose_spec

end SelmerRank
