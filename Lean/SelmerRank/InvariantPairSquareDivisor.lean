import SelmerRank.InvariantPairBadIdeal

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.IntegralInvariantDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

/-- Primewise square divisor inequality, including axes, in the
precise local normalization of the actual invariant pair. Outside
the exceptional set, a discriminant zero with nonzero gradient has
both invariants units and hence multiplicative reduction. -/
theorem squareDiscOrder_le_bad_and_quotient
    (hC : LocalConductorInput K) (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K)
    (h6 : v∉D.exceptionalPlaces K→(6:𝓞 K)∉v.asIdeal)
    (hlarge : v∈D.exceptionalPlaces K ∨ 2≤coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) :
    coeffOrder v (algebraMap (𝓞 K) K (D.eval x))≤(D.badOrder x v:ℤ)+
      2*(quotientExponent hC (pairClass (I.pairOfVector x hx)) v:ℤ) := by
  let p := I.pairOfVector x hx
  let E := pairClass p
  let ν := coeffOrder v (algebraMap (𝓞 K) K (D.eval x))
  have hν : 0≤ν := globalInteger_coeffOrder_nonneg v (D.eval x)
  change ν≤(D.badOrder x v:ℤ)+2*(quotientExponent hC E v:ℤ)
  by_cases hb : v∈D.exceptionalPlaces K ∨ D.singular (fun i=>HomogeneousDiscriminant.residueMap v (x i))
  · rw [HomogeneousDiscriminant.badOrder,ite_eq_left hb,Int.toNat_of_nonneg hν]
    omega
  · have hE := (not_or.mp hb).1
    have hs := (not_or.mp hb).2
    have hν2 : 2≤ν := hlarge.resolve_left hE
    have hmem : D.eval x∈v.asIdeal := by
      have hh : (1:ℤ)≤ν := by omega
      have h := (globalInteger_mem_primePower_iff v (D.eval x) hx 1).mpr hh
      simpa only [pow_one] using h
    have hz : D.eval (fun i=>HomogeneousDiscriminant.residueMap v (x i))=0 := by
      change MvPolynomial.eval _ (D.poly (LocalResidue v))=0
      rw [← D.eval_map]
      exact (HomogeneousDiscriminant.residueMap_eq_zero v _).mpr hmem
    have h6' : (6:LocalResidue v)≠0 := by
      have h := (HomogeneousDiscriminant.residueMap_eq_zero v (6:𝓞 K)).not.mpr (h6 hE)
      rwa [map_ofNat] at h
    have h23 : (2:LocalResidue v)≠0 ∧ (3:LocalResidue v)≠0 := by
      rw [← mul_ne_zero_iff]
      simpa only [show (2:LocalResidue v)*3=6 by ring] using h6'
    obtain ⟨ha,hb'⟩ := I.invariants_nonzero_of_smooth_zero h23.1 h23.2 _ hz hs
    rw [← I.evalA_map] at ha
    rw [← I.evalB_map] at hb'
    have hA : coeffOrder v p.val.1=0 := by
      rw [I.pairOfVector_A]
      exact globalInteger_coeffOrder_zero_of_residue v _ ha
    have hB : coeffOrder v p.val.2=0 := by
      rw [I.pairOfVector_B]
      exact globalInteger_coeffOrder_zero_of_residue v _ hb'
    have hw : weightedOrder v p=0 := by simp [weightedOrder,hA,hB]
    have hc : contentOrder v p=0 := by simp [contentOrder,hw]
    have hmin : primitiveMin v E=0 := by change weightedOrder v p % 12=0; simp [hw]
    have hdisc := I.pairOfVector_discOrder x hx v
    change ν=12*contentOrder v p+primitiveDisc v E at hdisc
    rw [hc,mul_zero,zero_add] at hdisc
    have hf : (actualConductorData hC).exponent E v=1 := by
      rw [actualConductor_exponent_eq,tame_localConductor_eq hC v E (h6 hE),tameFormula,hmin,ite_eq_left rfl,
        ← hdisc,ite_eq_right (by omega : ν≠0)]
    have hq := quotientExponent_eq hC E v
    rw [hf,← hdisc] at hq
    rw [HomogeneousDiscriminant.badOrder,ite_eq_right hb,Nat.cast_zero]
    omega

end SelmerRank.IntegralInvariantDiscriminant
