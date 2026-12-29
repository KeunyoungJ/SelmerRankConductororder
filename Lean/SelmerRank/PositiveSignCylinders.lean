import SelmerRank.LocalOppositeSigns

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localOppositeSignCylinders {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hS : LocalConductorStability hC)
    (hR : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (s : ℝ) (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (hv : (6:𝓞 K) ∉ v.asIdeal) :
    ∀ b : ZMod 2, ∃ A : Set (LocalIntegers v × LocalIntegers v), MeasurableSet A ∧
      0 < localWeightedProbability hC s v A ∧
      ∀ p ∈ A, p ∈ localQuotientStratum hC v 0 ∧ localRamifiedRatio R v d p = b := by
  obtain ⟨a,ha,hns⟩ := tameResidue_exists_nonsquare v hv
  let c := normBit (finiteUnitsMap v d) (-1)
  have hn (p : LocalIntegers v × LocalIntegers v) (hp : p ∈ residueGoodCylinder v (-a)) :
      localRamifiedRatio R v d p = 1+c := by
    have hA := hp.1 ▸ neg_ne_zero.mpr ha
    rw [localRamifiedRatio_zeroB R H hR hKT v d hodd p hv hA hp.2]
    have h := hp.1
    rw [h,neg_neg,ite_eq_right hns]
  have hs (p : LocalIntegers v × LocalIntegers v) (hp : p ∈ residueGoodCylinder v (-1)) :
      localRamifiedRatio R v d p = c := by
    have hA : IsLocalRing.residue (LocalIntegers v) p.1 ≠ 0 := hp.1 ▸ neg_ne_zero.mpr one_ne_zero
    rw [localRamifiedRatio_zeroB R H hR hKT v d hodd p hv hA hp.2]
    have h := hp.1
    rw [h,neg_neg,ite_eq_left ⟨1,by simp⟩,zero_add]
  intro b
  by_cases hb : b = c
  · refine ⟨residueGoodCylinder v (-1),residueGoodCylinder_measurable v _,
      residueGoodCylinder_positive hC hS s v hv _ (neg_ne_zero.mpr one_ne_zero),?_⟩
    intro p hp
    exact ⟨residueGoodCylinder_stratum hC v hv _ (neg_ne_zero.mpr one_ne_zero) hp,(hs p hp).trans hb.symm⟩
  · have hbit : ∀ b c : ZMod 2, b ≠ c → b = 1+c := by
      intro b c
      fin_cases b <;> fin_cases c <;> intro hh <;> first | exact (hh rfl).elim | rfl
    have he := hbit b c hb
    refine ⟨residueGoodCylinder v (-a),residueGoodCylinder_measurable v _,
      residueGoodCylinder_positive hC hS s v hv _ (neg_ne_zero.mpr ha),?_⟩
    intro p hp
    exact ⟨residueGoodCylinder_stratum hC v hv _ (neg_ne_zero.mpr ha) hp,(hn p hp).trans he.symm⟩

theorem tamePrime_exists (K : Type) [Field K] [NumberField K] :
    ∃ v : FinitePrime K, (6:𝓞 K) ∉ v.asIdeal := by
  let R := 𝓞 K
  have hn : Ideal.span {(5:R)} ≠ ⊤ := by
    intro h
    have he := Ideal.absNorm_eq_one_iff.mpr h
    rw [Ideal.absNorm_span_singleton,show (5:R) = algebraMap ℤ R 5 by norm_num,
      Algebra.norm_algebraMap,Int.natAbs_pow,NumberField.RingOfIntegers.rank] at he
    exact (Nat.one_lt_pow (Module.finrank_pos (R := ℚ) (M := K)).ne' (by decide : 1 < (5:ℤ).natAbs)).ne' he
  obtain ⟨m,hm,h5m⟩ := Ideal.exists_le_maximal (Ideal.span {(5:R)}) hn
  let v : FinitePrime K := ⟨m,hm.isPrime,fun hz => by
    have hh := h5m (Ideal.subset_span (by simp : (5:R) ∈ ({5}:Set R)))
    rw [hz,Ideal.mem_bot] at hh
    exact Nat.cast_ne_zero.mpr (by decide : (5:ℕ) ≠ 0) hh⟩
  refine ⟨v,?_⟩
  intro h6
  have h5' := h5m (Ideal.subset_span (by simp : (5:R) ∈ ({5}:Set R)))
  have h1 : (1:R) ∈ v.asIdeal := by
    rw [show (1:R) = 6-5 by norm_num]
    exact v.asIdeal.sub_mem h6 h5'
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

end SelmerRank
