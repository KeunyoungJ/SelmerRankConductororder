import SelmerRank.CellLocalReplacement
import SelmerRank.RawIndexDiscrepancy

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def recordDiscBound (a : DiscConductorRecord K) (v : FinitePrime K) : ℕ :=
  if hv : v ∈ a.1 then (a.2 ⟨v,hv⟩).1 else 1

theorem cellLocalEvent_discBound {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ)
    (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (hp : p ∈ cellLocalEvent R H Γ a b v) :
    p ∈ localDiscBoundRegion v (recordDiscBound a v) := by
  refine (localDiscBoundRegion_iff v _ p).mpr ⟨hp.1,?_⟩
  have he := hp.2.1
  unfold localRecordAt at he
  by_cases hv : v ∈ a.1
  · rw [recordValue,dite_eq_left hv] at he
    split_ifs at he
    have hh := congrArg Prod.fst (Option.some.inj he)
    rw [recordDiscBound,dite_eq_left hv,← hh]
    rfl
  · rw [recordValue,dite_eq_right hv] at he
    have hh : ¬ (v ∈ twistSpecialPrimes H Γ ∨ 2 ≤ (localDiscConductorData hC v p).1) := by
      intro h
      rw [ite_eq_left h] at he
      contradiction
    push Not at hh
    rw [recordDiscBound,dite_eq_right hv]
    exact Nat.le_of_lt_succ hh.2

theorem cellLocalSignature_uniform {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K)
    (v : FinitePrime K) (L : ℕ) :
    ∃ n : ℕ, ∀ p ∈ localDiscBoundRegion v L, ∀ q ∈ localDiscBoundRegion v L,
      localPairCongruent v n p q → localCellSignature R H Γ v p = localCellSignature R H Γ v q := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  obtain ⟨n₀,hn₀⟩ := localDiscConductorData_uniform hC (localRootStability_conductor R hR) v L
  choose n hn using fun d : Γ.val => localRootTest_uniform R H hR v (squareClassRepresentative d.val) L
  let N := max n₀ (Finset.univ.sup n)
  refine ⟨N,?_⟩
  intro p hp q hq he
  refine Prod.ext (hn₀ p hp q hq (localPairCongruent_mono (le_max_left _ _) he)) ?_
  funext d hv
  exact hn d p hp q hq (localPairCongruent_mono ((Finset.le_sup (Finset.mem_univ d)).trans (le_max_right _ _)) he)

theorem cellLocalEvent_uniform {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K)
    (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ) (v : FinitePrime K) :
    ∃ n : ℕ, ∀ p q : LocalIntegers v × LocalIntegers v, localPairCongruent v n p q →
      (p ∈ cellLocalEvent R H Γ a b v ↔ q ∈ cellLocalEvent R H Γ a b v) := by
  let L := recordDiscBound a v
  obtain ⟨n,hn⟩ := cellLocalSignature_uniform R H hR Γ v L
  let N := max 6 (max (L+1) n)
  refine ⟨N,?_⟩
  have hforward : ∀ p q : LocalIntegers v × LocalIntegers v, localPairCongruent v N p q →
      p ∈ cellLocalEvent R H Γ a b v → q ∈ cellLocalEvent R H Γ a b v := by
    intro p q he hp
    have hp' := cellLocalEvent_discBound R H Γ a b v p hp
    have hq : q ∈ localDiscBoundRegion v L := by
      refine ⟨(localPrimitive_congruent (le_max_left _ _) he).mp hp'.1,?_⟩
      exact fun hh => hp'.2 ((localResidueIdeal_congruent ((le_max_left _ _).trans (le_max_right _ _))
        (localDiscriminant_congruent he)).mpr hh)
    have hd := hn p hp' q hq (localPairCongruent_mono ((le_max_right _ _).trans (le_max_right _ _)) he)
    refine ⟨(localDiscBoundRegion_iff v L q).mp hq |>.1,?_,?_⟩
    · have hh := congrArg Prod.fst hd
      change localDiscConductorData hC v p = localDiscConductorData hC v q at hh
      have hr := hp.2.1
      unfold localRecordAt at hr ⊢
      rwa [← hh]
    · intro d hv
      have hh := congrArg (fun z : LocalCellSignature H Γ v => z.2 d hv) hd
      exact hh.symm.trans (hp.2.2 d hv)
  exact fun p q he => ⟨hforward p q he,hforward q p (localPairCongruent_symm he)⟩

theorem cellLocalEvent_quotient {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ)
    (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (hp : p ∈ cellLocalEvent R H Γ a b v)
    (hS : twistSpecialPrimes H Γ ⊆ a.1) :
    p ∈ localQuotientStratum hC v (recordQuotient a v) := by
  refine ⟨hp.1.1,hp.1.2,?_⟩
  have h := hp.2.1
  by_cases hv : v ∈ a.1
  · rw [recordValue,dite_eq_left hv,localRecordAt] at h
    split_ifs at h
    have hh := Option.some.inj h
    rw [recordQuotient,dite_eq_left hv,← hh]
    rfl
  · rw [recordValue,dite_eq_right hv] at h
    have hdisc := (localDiscBoundRegion_iff v _ p).mp (cellLocalEvent_discBound R H Γ a b v p hp)
    rw [recordDiscBound,dite_eq_right hv] at hdisc
    have ht : (6:𝓞 K) ∉ v.asIdeal := fun hh =>
      hv (hS (wild_subset_twistSpecialPrimes H Γ ((mem_wildPlaces v).mpr hh)))
    rw [recordQuotient,dite_eq_right hv]
    have hf := localConductor_tame_primitive hC v p ht hp.1.1 hp.1.2
    have hle := localConductor_le_disc hC v p hp.1.2
    obtain ⟨_,_,h16⟩ := tameInvariant_unit v ht
    have he : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
      apply residueThreshold_injective
      rw [← localNatOrder_val v _ hp.1.2,← localNatOrder_val v _ (localDisc_nonzero v p hp.1.2)]
      change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) = _
      rw [map_mul,h16,one_mul]
    by_cases hF : localForm v p ∈ localResidueIdeal v 1
    · rw [ite_eq_left hF] at hf
      by_cases hA : p.1 ∈ localResidueIdeal v 1
      · rw [ite_eq_left hA] at hf
        omega
      · rw [ite_eq_right hA] at hf
        unfold localQuotientOrder
        omega
    · rw [ite_eq_right hF] at hf
      have hh : localNatOrder v (localForm v p) = 0 := by
        rw [localResidueIdeal_iff,not_or,not_le] at hF
        omega
      unfold localQuotientOrder
      omega

end SelmerRank
