import SelmerRank.HigherFiveResidue
import SelmerRank.HigherSparseBox
import SelmerRank.HigherMissedOrder

/-! At good reduction the integral model is in the same residue orbit
as an integral section. Bad reduction is included in the singular set. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
noncomputable section
open NumberField Matrix IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open WeilPairAction PfaffianWeilGroup PfaffianWeilLocal WeilPairCoset PfaffianAdelicAction HomogeneousDiscriminant
attribute [local instance] PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

local notation "O" => LocalIntegers v
local notation "E" => LocalField v
local notation "ι" => Subring.subtype (ValuationSubring.toSubring (LocalIntegers v))
local notation "r" => IsLocalRing.residue (LocalIntegers v)

theorem five_unit_lift (hInv : FisherPfaffianRelativeInvariantInput)
    (x y : Fin 50 → O) (g : GroupFive E) (hg : g • (ι ∘ y) = ι ∘ x)
    (hu : IsUnit (pfaffianDiscriminant x)) :
    ∃ l : PfaffianIntegralGroup.Kernel O,
      pfaffianActionMatrix l.val.2.val l.val.1.val *ᵥ x = y := by
  have hν : pfaffianDiscriminantOrder v x = 0 := by
    rw [pfaffianDiscriminantOrder,pfaffianIntegralPolynomialValue_eq_disc]
    have hv := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
    change localValuation v (↑(pfaffianDiscriminant x):E) = 1 at hv
    rw [localNatOrder_val v _ hu.ne_zero,residueThreshold,←WithZero.exp_zero,
      WithZero.exp_injective.eq_iff] at hv
    omega
  have hd : integralPolynomialValue v pfaffianDiscriminantPolynomial x ≠ 0 := by
    rw [pfaffianIntegralPolynomialValue_eq_disc]
    exact hu.ne_zero
  let a : allFive v x := ⟨coset _ 1,1,by
    rw [Chart.act_one]
    exact fun i => (x i).property,rfl⟩
  let b : allFive v x := ⟨coset _ g⁻¹,g⁻¹,by
    have he : g⁻¹ • (ι ∘ x) = ι ∘ y := inv_smul_eq_iff.mpr hg.symm
    change localVectorIntegral v (g⁻¹ • (ι ∘ x))
    rw [he]
    exact fun i => (y i).property,rfl⟩
  have hcard := (Nat.card_eq_one_iff_unique.mp (allFive_one v hInv x hd hν)).1
  have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact (congrArg Subtype.val (hcard.elim b a)))
  rw [inv_inv,one_mul] at hrel
  obtain ⟨k,hk,he⟩ := hrel
  obtain ⟨l,rfl⟩ := PfaffianIntegralLift.integral_kernel_surjective v k hk
  refine ⟨l,?_⟩
  have hx : (project (PfaffianIntegralGroup.mapKernel ι l))⁻¹ • (ι ∘ x) = ι ∘ y := by
    rw [show project (PfaffianIntegralGroup.mapKernel ι l) = g from he]
    exact inv_smul_eq_iff.mpr hg.symm
  have hx' := (smul_project (PfaffianIntegralGroup.mapKernel ι l) (ι ∘ x)).symm.trans hx
  rw [←pfaffianActionMatrix_field] at hx'
  funext i
  apply Subtype.ext
  change ι ((pfaffianActionMatrix l.val.2.val l.val.1.val *ᵥ x) i) = _
  rw [RingHom.map_mulVec,pfaffianActionMatrix_map]
  exact congrFun hx' i


theorem five_local_reduction (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:LocalResidue v) ≠ 0) (x : Fin 50 → O) (A B : O)
    (g : GroupFive E) (hg : g • (ι ∘ SectionKernel.pfaffianSection A B) = ι ∘ x) :
    (r ∘ x) ∈ fiveCandidates h₂ := by
  by_cases hn : pfaffianDiscriminant (r ∘ x) = 0
  · exact Or.inl hn
  have hu : IsUnit (pfaffianDiscriminant x) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [pfaffianDiscriminant_map]
    exact hn
  obtain ⟨l,hl⟩ := five_unit_lift v hInv x _ g hg hu
  let k₀ : Kernel (LocalResidue v) := PfaffianIntegralGroup.mapKernel r l
  let C := five_residue h₂
  have ht : C.act (project k₀)⁻¹ (r ∘ x) = SectionKernel.pfaffianSection (r A) (r B) := by
    rw [show project k₀ = C.project k₀ from rfl,C.act_project]
    change pfaffianVectorTransform _ k₀.val.2.val k₀.val.1.val = _
    rw [←pfaffianActionMatrix_field,←pfaffianSection_map]
    funext i
    have he := congrArg r (congrFun hl i)
    rw [RingHom.map_mulVec,pfaffianActionMatrix_map] at he
    exact he
  let := C.action
  have hw : (project k₀)⁻¹ • (r ∘ x) = SectionKernel.pfaffianSection (r A) (r B) := ht
  exact Or.inr ⟨(r A,r B),project k₀,(inv_smul_eq_iff.mp hw).symm⟩

def fiveException (z : Fin 50 → 𝓞 K) : Prop :=
  ∃ A B : 𝓞 K, (algebraMap (𝓞 K) K ∘ z) ∈
    MulAction.orbit (GroupFive K) (SectionKernel.pfaffianSection (A:K) (B:K))

theorem five_residue_reduction (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:LocalResidue v) ≠ 0) (z : Fin 50 → 𝓞 K) (hz : fiveException z) :
    (fun i => residueMap v (z i)) ∈ fiveCandidates h₂ := by
  obtain ⟨A,B,g,hg⟩ := hz
  let ψ := algebraMap (𝓞 K) O
  let φ := algebraMap K E
  let x := ψ ∘ z
  have he := PfaffianAdelicAction.smul_map φ g (SectionKernel.pfaffianSection (A:K) (B:K))
  change g • SectionKernel.pfaffianSection (A:K) (B:K) = _ at hg
  rw [hg] at he
  have hy : φ ∘ SectionKernel.pfaffianSection (A:K) (B:K) =
      ι ∘ SectionKernel.pfaffianSection (ψ A) (ψ B) := by
    rw [show φ ∘ _ = _ from pfaffianSection_map φ (A:K) (B:K),
      show ι ∘ _ = _ from pfaffianSection_map ι (ψ A) (ψ B)]
    rfl
  rw [hy] at he
  rw [show (fun i => residueMap v (z i)) = r ∘ x from funext fun i => residueMap_eq_local v _]
  exact five_local_reduction v hInv h₂ x _ _ _ he.symm


theorem five_residue_set (hInv : FisherPfaffianRelativeInvariantInput)
    (p : ℕ) (hp : p.Prime) (hl : 20000 ≤ p) (v : FinitePrime K) (hv : (p:𝓞 K) ∈ v.asIdeal) :
    ∃ A : Set (Fin 50 → LocalResidue v),
      64*A.ncard ≤ 63*(Nat.card (LocalResidue v))^50 ∧
      ∀ z, fiveException z → (fun i => residueMap v (z i)) ∈ A := by
  have hc : residueCharacteristic v = p :=
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd ((residue_nat_eq_zero_iff v p).mpr hv))).resolve_left
      (residueCharacteristic_prime v).ne_one
  have hn (m : ℕ) (hm : 0 < m) (h : m < p) : (m:LocalResidue v) ≠ 0 := by
    intro he
    have hd : residueCharacteristic v ∣ m := ringChar.dvd he
    rw [hc] at hd
    exact h.not_ge (Nat.le_of_dvd hm hd)
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have hq : 20000 ≤ Nat.card (LocalResidue v) := by
    rw [Nat.card_eq_fintype_card]
    exact hl.trans (Nat.le_of_dvd Fintype.card_pos (by
      rw [←hc]
      exact ringChar.dvd (FiniteField.cast_card_eq_zero (LocalResidue v))))
  have h₂ : (2:LocalResidue v) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  refine ⟨fiveCandidates h₂,five_candidates_bound h₂
    (by simpa using hn 3 (by decide) (by omega)) (by simpa using hn 5 (by decide) (by omega)) hq,
    fun z hz => five_residue_reduction v hInv h₂ z hz⟩

theorem sparse_box_five {k c : ℕ} {b ε s β η : ℝ} (hInv : FisherPfaffianRelativeInvariantInput)
    (h : BadPowers 50 60 (Module.finrank ℚ K) k c b ε s β η)
    (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ Z : ℝ, 1 ≤ Z →
      let T := {z : Fin 50 → 𝓞 K | (∀ i, z i ∈ integralArchBox
        (R*Z^(boxExponent 60 (Module.finrank ℚ K) ε))) ∧ fiveException z}
      T.Finite ∧ (T.ncard:ℝ) ≤ M*Z^(5/6 - 1/(16*(60:ℝ)*Module.finrank ℚ K)) :=
  sparse_box (by decide) (by decide) (by decide) h fiveException 20000 (five_residue_set hInv) R hR

open HigherSiegel HigherWeilNormalized

theorem five_exception (hC : LocalConductorInput K) (a : ClassGroup (𝓞 K))
    (X Z : ℝ) (p : Pair K) (hp : p ∈ pairs hC a X Z)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (y : Fin 50 → K) (z : Fin 50 → 𝓞 K)
    (hz : ∀ i, (z i:K) = (u:K)*y i)
    (hy : y ∈ MulAction.orbit (GroupFive K) (sectionFive ![p.val.1,p.val.2])) :
    fiveException z := by
  have hr : p ∈ rawPairs (chosenContent a) (2*Z) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hA,hB⟩ := rawPair_coeff_integral_ideal _ _ _ hr
  obtain ⟨A,_,ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hA
  obtain ⟨B,_,hb⟩ := (FractionalIdeal.mem_coeIdeal _).mp hB
  have h := small_section_scale p y (u:K) hu hy
  refine ⟨u^20*A,u^30*B,?_⟩
  change _ ∈ MulAction.orbit (GroupFive K) (SectionKernel.pfaffianSection
    (algebraMap (𝓞 K) K (u^20*A)) (algebraMap (𝓞 K) K (u^30*B)))
  rw [show algebraMap (𝓞 K) K ∘ z = (u:K) • y from funext hz,map_mul,map_pow,map_mul,map_pow,ha,hb]
  exact h

end SelmerRank.HigherRecord
