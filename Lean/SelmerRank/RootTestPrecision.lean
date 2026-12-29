import SelmerRank.LocalRootTests

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- DDL Proposition 3.3 for arbitrary nonsingular local Weierstrass
equations, restricted to coefficient perturbations in a residue ball. -/
def LocalRootStability {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) : Prop :=
  ∀ (v : FinitePrime K) (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∃ n : ℕ, ∀ V : WeierstrassCurve (LocalField v),
      localValuation v (V.a₁-W.a₁) ≤ residueThreshold n →
      localValuation v (V.a₂-W.a₂) ≤ residueThreshold n →
      localValuation v (V.a₃-W.a₃) ≤ residueThreshold n →
      localValuation v (V.a₄-W.a₄) ≤ residueThreshold n →
      localValuation v (V.a₆-W.a₆) ≤ residueThreshold n →
      V.Δ ≠ 0 ∧ localConductorExponent v hC W = localConductorExponent v hC V ∧
        R.bit v W = R.bit v V

def localRootTestData {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (v : FinitePrime K) (d : Kˣ) (p : LocalIntegers v × LocalIntegers v) :
    ℕ × ℕ × ZMod 2 × ZMod 2 × ZMod 2 :=
  (localConductorExponent v hC (localEquation v p),
    localConductorExponent v hC (localTwistEquation v d p),
    R.bit v (localEquation v p), R.bit v (localTwistEquation v d p),
    normBit (finiteUnitsMap v d) (localDiscUnit v p))

theorem localTwistEquation_nonsingular (v : FinitePrime K) (d : Kˣ) (p : LocalIntegers v × LocalIntegers v)
    (hn : localForm v p ≠ 0) : (localTwistEquation v d p).Δ ≠ 0 := by
  let u := algebraMap K (LocalField v) (d:K)
  have he : (localTwistEquation v d p).Δ = u^6*(localEquation v p).Δ := by
    rw [localEquation_disc]
    simp [localTwistEquation,localDiscriminant,localForm,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,u]
    change -(8*(2*(u^2*(p.1:LocalField v)))^3)-27*(4*(u^3*(p.2:LocalField v)))^2 =
      -(u^6*(16*(4*(p.1:LocalField v)^3+27*(p.2:LocalField v)^2)))
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr d.ne_zero))
    (localEquation_nonsingular v p hn)

theorem localRootStability_conductor {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hR : LocalRootStability R) : LocalConductorStability hC := by
  intro v p hp
  obtain ⟨n,hn⟩ := hR v (localEquation v p) (localEquation_nonsingular v p hp)
  refine ⟨n,?_⟩
  intro q hq
  have hqr := localPairCongruent_symm hq
  have hh := hn (localEquation v q)
    (by simp [localEquation]) (by simp [localEquation]) (by simp [localEquation])
    hqr.1 hqr.2
  refine ⟨?_,hh.2.1⟩
  intro he
  exact hh.1 (by rw [localEquation_disc,localDiscriminant,he,mul_zero]; rfl)

theorem localTwist_perturbation (v : FinitePrime K) (d : Kˣ) (n : ℕ) :
    ∃ m : ℕ, ∀ p q : LocalIntegers v × LocalIntegers v, localPairCongruent v m p q →
      localValuation v ((localTwistEquation v d q).a₄-(localTwistEquation v d p).a₄) ≤ residueThreshold n ∧
      localValuation v ((localTwistEquation v d q).a₆-(localTwistEquation v d p).a₆) ≤ residueThreshold n := by
  let u := algebraMap K (LocalField v) (d:K)
  let k := ordPrime K v d
  let m := n+3*k.natAbs
  have hu : localValuation v u = WithZero.exp (-k) := by
    rw [show u = algebraMap K (LocalField v) (d:K) from rfl,localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit]
  refine ⟨m,?_⟩
  intro p q h
  have hh := localPairCongruent_symm h
  constructor
  · change localValuation v (u^2*(q.1:LocalField v)-u^2*(p.1:LocalField v)) ≤ _
    rw [← mul_sub,map_mul,map_pow,hu,← WithZero.exp_nsmul,nsmul_eq_mul]
    refine (mul_le_mul le_rfl (show localValuation v ((q.1:LocalField v)-p.1) ≤ residueThreshold m from hh.1)
      zero_le zero_le).trans ?_
    rw [residueThreshold,residueThreshold,← WithZero.exp_add,WithZero.exp_le_exp]
    dsimp [m]
    omega
  · change localValuation v (u^3*(q.2:LocalField v)-u^3*(p.2:LocalField v)) ≤ _
    rw [← mul_sub,map_mul,map_pow,hu,← WithZero.exp_nsmul,nsmul_eq_mul]
    refine (mul_le_mul le_rfl (show localValuation v ((q.2:LocalField v)-p.2) ≤ residueThreshold m from hh.2)
      zero_le zero_le).trans ?_
    rw [residueThreshold,residueThreshold,← WithZero.exp_add,WithZero.exp_le_exp]
    dsimp [m]
    omega

theorem localRootTest_uniform {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (v : FinitePrime K) (d : Kˣ) (L : ℕ) :
    ∃ n, ∀ p ∈ localDiscBoundRegion v L, ∀ q ∈ localDiscBoundRegion v L,
      localPairCongruent v n p q → localRootTestData R v d p = localRootTestData R v d q := by
  apply uniformLocalCongruence v _ (localDiscBoundRegion_compact v L)
  intro p hp
  have hpn := localDiscBoundRegion_nonsingular v L p hp
  obtain ⟨n₁,hn₁⟩ := hR v (localEquation v p) (localEquation_nonsingular v p hpn)
  obtain ⟨n₂,hn₂⟩ := hR v (localTwistEquation v d p) (localTwistEquation_nonsingular v d p hpn)
  obtain ⟨m,hm⟩ := localTwist_perturbation v d n₂
  let n := max (max n₁ m) (L+2*localNatOrder v 2+1)
  refine ⟨n,?_⟩
  intro q hq hc
  have hqn := localDiscBoundRegion_nonsingular v L q hq
  have h₁ := localPairCongruent_mono ((le_max_left _ _).trans (le_max_left _ _)) hc
  have h₁' := localPairCongruent_symm h₁
  have hW := hn₁ (localEquation v q) (by simp [localEquation])
    (by simp [localEquation]) (by simp [localEquation]) h₁'.1 h₁'.2
  have hV' := hm p q (localPairCongruent_mono ((le_max_right _ _).trans (le_max_left _ _)) hc)
  have hV := hn₂ (localTwistEquation v d q) (by simp [localTwistEquation])
    (by simp [localTwistEquation]) (by simp [localTwistEquation]) hV'.1 hV'.2
  have hnorm : normBit (finiteUnitsMap v d) (localDiscUnit v q) =
      normBit (finiteUnitsMap v d) (localDiscUnit v p) := by
    apply normBit_close v _ _ _ (H.finite_index v d)
    have hd : localNatOrder v (localDiscriminant v p) ≤ L := by
      have hh := hp.2
      rw [localResidueIdeal_iff,not_or,not_le] at hh
      omega
    unfold localDiscUnit
    rw [dite_eq_left (localEquation_nonsingular v p hpn),dite_eq_left (localEquation_nonsingular v q hqn)]
    simp only [Units.val_mk0]
    rw [localEquation_disc,localEquation_disc]
    have hne : (localDiscriminant v p : LocalField v) ≠ 0 := fun h => localDisc_nonzero v p hpn (Subtype.ext h)
    rw [show (localDiscriminant v q:LocalField v)/(localDiscriminant v p:LocalField v)-1 =
      ((localDiscriminant v q:LocalField v)-(localDiscriminant v p:LocalField v))/(localDiscriminant v p:LocalField v)
      by field_simp]
    rw [map_div₀,localNatOrder_val v _ (localDisc_nonzero v p hpn),
      div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),residueThreshold_mul]
    exact (show localValuation v ((localDiscriminant v q:LocalField v)-(localDiscriminant v p:LocalField v))
      ≤ residueThreshold n from localDiscriminant_congruent (localPairCongruent_symm hc)).trans
      (residueThreshold_antitone (by unfold n; omega))
  simp only [localRootTestData,hW.2.1,hW.2.2,hV.2.1,hV.2.2,hnorm]

end SelmerRank
