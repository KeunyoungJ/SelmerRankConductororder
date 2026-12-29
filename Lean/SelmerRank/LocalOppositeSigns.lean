import SelmerRank.GoodRamifiedNorm

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- DDL Theorem 1.5 in the good, ramified quadratic case. The norm quotient
is the quotient by the actual point norm from the quadratic extension. -/
def KramerTunnellGoodInput {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) : Prop :=
  ∀ (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v) (n : ℕ),
    (6:𝓞 K) ∉ v.asIdeal → localValuation v (localEquation v p).Δ = 1 →
    Nat.card (ellipticNormQuotient v d hodd p) = 2^n →
    R.bit v (localTwistEquation v d p) + R.bit v (localEquation v p) +
      normBit (finiteUnitsMap v d) (-1*localDiscUnit v p) = (n:ZMod 2)

def localRamifiedRatio {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (v : FinitePrime K) (d : Kˣ) (p : LocalIntegers v × LocalIntegers v) : ZMod 2 :=
  R.bit v (localTwistEquation v d p) + R.bit v (localEquation v p) +
    normBit (finiteUnitsMap v d) (localDiscUnit v p)

theorem localRamifiedRatio_zeroB {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hA : IsLocalRing.residue (LocalIntegers v) p.1 ≠ 0)
    (hB : IsLocalRing.residue (LocalIntegers v) p.2 = 0) :
    localRamifiedRatio R v d p =
      (if ∃ y : LocalResidue v, y^2 = -(IsLocalRing.residue (LocalIntegers v) p.1) then 0 else 1) +
        normBit (finiteUnitsMap v d) (-1) := by
  have hc := goodRamifiedNorm_zeroB_card hR v d hodd p hv hA hB
  let n := if ∃ y : LocalResidue v, y^2 = -(IsLocalRing.residue (LocalIntegers v) p.1) then 2 else 1
  have hn : Nat.card (ellipticNormQuotient v d hodd p) = 2^n := by
    by_cases hs : ∃ y : LocalResidue v, y^2 = -(IsLocalRing.residue (LocalIntegers v) p.1)
    · simp [hc,n,hs]
    · simp [hc,n,hs]
  have h := hKT v d hodd p n hv (localResidueUnit_good v p hv hA hB) hn
  rw [normBit_mul _ (H.finite_index v d)] at h
  have hh : localRamifiedRatio R v d p + normBit (finiteUnitsMap v d) (-1) = (n:ZMod 2) := by
    unfold localRamifiedRatio
    rw [← h]
    ring
  have he := congrArg (fun x : ZMod 2 => x+normBit (finiteUnitsMap v d) (-1)) hh
  rw [add_assoc,bit_add_self,add_zero] at he
  rw [he]
  by_cases hs : ∃ y : LocalResidue v, y^2 = -(IsLocalRing.residue (LocalIntegers v) p.1)
  · simp only [hs,n,ite_true,Nat.cast_ofNat]
    have hz : (2:ZMod 2) = 0 := by decide
    rw [hz]
  · simp [hs,n]

/-- A positive cylinder at the chosen odd prime is obtained by specifying
A's nonzero residue and B's zero residue. Its unweighted quotient order
is zero and the local tilted mass is therefore positive. -/
def residueGoodCylinder (v : FinitePrime K) (a : LocalResidue v) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | IsLocalRing.residue (LocalIntegers v) p.1 = a ∧ IsLocalRing.residue (LocalIntegers v) p.2 = 0}

theorem residueGoodCylinder_eq (v : FinitePrime K) (a : LocalResidue v)
    (x : LocalIntegers v) (hx : Ideal.Quotient.mk (IsLocalRing.maximalIdeal (LocalIntegers v)) x = a) :
    residueGoodCylinder v a =
      ((Ideal.Quotient.mk (localResidueIdeal v 1)) ⁻¹'
        {Ideal.Quotient.mk _ x}) ×ˢ (localResidueIdeal v 1 : Set (LocalIntegers v)) := by
  ext p
  change (IsLocalRing.residue (LocalIntegers v) p.1 = a ∧
    IsLocalRing.residue (LocalIntegers v) p.2 = 0) ↔
      (Ideal.Quotient.mk (localResidueIdeal v 1) p.1 = Ideal.Quotient.mk _ x ∧ p.2 ∈ localResidueIdeal v 1)
  rw [← hx]
  change ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (LocalIntegers v)) p.1 = Ideal.Quotient.mk _ x) ∧
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal (LocalIntegers v)) p.2 = 0) ↔ _
  rw [Ideal.Quotient.eq,Ideal.Quotient.eq,Ideal.Quotient.eq_zero_iff_mem,localResidueIdeal_one]

theorem residueGoodCylinder_measurable (v : FinitePrime K) (a : LocalResidue v) :
    MeasurableSet (residueGoodCylinder v a) := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
  rw [residueGoodCylinder_eq v a x hx]
  exact (localResidue_fiber_open v 1 _).measurableSet.prod (localResidueIdeal_open v 1).measurableSet

theorem residueGoodCylinder_mass (v : FinitePrime K) (a : LocalResidue v) :
    (localPairHaar v).real (residueGoodCylinder v a) = 1/primeNorm v^2 := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
  rw [residueGoodCylinder_eq v a x hx,localPairHaar,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,
    ← Measure.real_def,localResidue_fiber_mass,localResidueIdeal_mass,← mul_div_mul_comm,one_mul,← pow_add]

theorem residueGoodCylinder_stratum (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (a : LocalResidue v) (ha : a ≠ 0) :
    residueGoodCylinder v a ⊆ localQuotientStratum hC v 0 := by
  intro p hp
  have hA : IsLocalRing.residue (LocalIntegers v) p.1 ≠ 0 := hp.1 ▸ ha
  have hd := localResidueUnit_good v p hv hA hp.2
  have hn : localForm v p ≠ 0 := by
    intro h
    rw [localEquation_disc,localDiscriminant,h,mul_zero] at hd
    simp at hd
  have hprim : localPrimitive v p := Or.inl (by
    intro h
    exact hA ((IsLocalRing.residue_eq_zero_iff _).mpr (by
      rw [← localResidueIdeal_one]
      exact localResidueIdeal_mono v (by decide : 1 ≤ 4) h)))
  have hl : localNatOrder v (localDiscriminant v p) = 0 := by
    rw [localEquation_disc,localNatOrder_val v _ (localDisc_nonzero v p hn)] at hd
    exact (residueThreshold_injective (hd.trans (by simp [residueThreshold])) )
  have hf := localConductor_le_disc hC v p hn
  exact ⟨hprim,hn,by unfold localQuotientOrder; omega⟩

theorem residueGoodCylinder_positive (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (s : ℝ)
    (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (a : LocalResidue v) (ha : a ≠ 0) :
    0 < localWeightedProbability hC s v (residueGoodCylinder v a) := by
  have hm : 0 < localPairHaar v (residueGoodCylinder v a) := by
    have h := residueGoodCylinder_mass v a
    have hpos : 0 < (localPairHaar v).real (residueGoodCylinder v a) := by rw [h]; exact div_pos zero_lt_one (pow_pos (primeNorm_pos v) _)
    exact pos_iff_ne_zero.mpr (fun hz => hpos.ne' (by simp [Measure.real_def,hz]))
  have hw : 0 < weightedLocalMeasure hC s v (residueGoodCylinder v a) := by
    rw [weightedLocalMeasure_apply hC hS s v _ (residueGoodCylinder_measurable v a)]
    have hh : localQuotientStratum hC v 0 ∩ residueGoodCylinder v a = residueGoodCylinder v a :=
      inter_eq_right.mpr (residueGoodCylinder_stratum hC v hv a ha)
    have he := ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal (primeNorm v^(s*(j:ℝ))) *
      localPairHaar v (localQuotientStratum hC v j ∩ residueGoodCylinder v a)) 0
    simp only [Nat.cast_zero,mul_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul,hh] at he
    exact hm.trans_le he
  rw [localWeightedProbability,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos (by simp [ENNReal.ofReal_ne_top]) hw.ne'

end SelmerRank
