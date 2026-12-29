import SelmerRank.HigherRationalFiber
import SelmerRank.HigherBetaCosets
import SelmerRank.SquareTwistParity

/-! The invariant of a cleared vector is a fixed square twist of the
original pair. This relates the support and the shell bounds of both. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant QuarticPoint

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

omit [NumberField K] in
theorem cleared_pair (u : 𝓞 K) (y : Fin (n+1) → K) (z : Fin (n+1) → 𝓞 K)
    (hz : D.eval z ≠ 0) (h : ∀ i, (z i:K) = (u:K) * y i)
    (p : Pair K) (w : Kˣ) (k : ℕ)
    (hA : I.A.IsHomogeneous (4*k)) (hB : I.B.IsHomogeneous (6*k))
    (h₁ : (u:K)^(4*k) * I.evalA y = (w:K)^4 * p.val.1)
    (h₂ : (u:K)^(6*k) * I.evalB y = (w:K)^6 * p.val.2) :
    I.pairOfVector z hz = twistPair (w^2) p := by
  have he : (fun i => algebraMap (𝓞 K) K (z i)) = fun i => (u:K)*y i := funext h
  apply Subtype.ext
  apply Prod.ext
  · rw [I.pairOfVector_A,I.evalA_map,he,IntegralInvariantDiscriminant.evalA,
      homogeneous_evaluation_scale (hA.map (Int.castRingHom K))]
    change (u:K)^(4*k) * I.evalA y = ((↑(w^2):K)^2)*p.val.1
    rw [h₁,show (↑(w^2):K) = (w:K)^2 by simp]
    ring
  · rw [I.pairOfVector_B,I.evalB_map,he,IntegralInvariantDiscriminant.evalB,
      homogeneous_evaluation_scale (hB.map (Int.castRingHom K))]
    change (u:K)^(6*k) * I.evalB y = ((↑(w^2):K)^3)*p.val.2
    rw [h₂,show (↑(w^2):K) = (w:K)^2 by simp]
    ring

theorem cleared_good_twist (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0)
    (p : Pair K) (w : Kˣ) (h : I.pairOfVector z hz = twistPair (w^2) p)
    (v : FinitePrime K) (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (D.eval z))) :
    GoodAt v (shortCurve p) := by
  apply cleared_good I z hz p _ v hv
  rw [h]
  exact (twist_pair_mk (w^2) p).symm.trans (twist_square_identity w (pairClass p))

theorem cleared_singular (k : ℕ) (hk : 0 < k)
    (hA : I.A.IsHomogeneous (4*k)) (hB : I.B.IsHomogeneous (6*k))
    (z : Fin (n+1) → 𝓞 K) (v : FinitePrime K) (hz : ∀ i, residueMap v (z i) = 0) :
    D.singular (fun i => residueMap v (z i)) := by
  rw [show (fun i => residueMap v (z i)) = (fun _ => (0:LocalResidue v)*0) from
    funext fun i => (hz i).trans (zero_mul _).symm]
  apply I.singular_of_zero_invariants
  · rw [IntegralInvariantDiscriminant.evalA,homogeneous_evaluation_scale (hA.map (Int.castRingHom _))
      (0:LocalResidue v) (fun _ => 0),zero_pow (by omega),zero_mul]
  · rw [IntegralInvariantDiscriminant.evalB,homogeneous_evaluation_scale (hB.map (Int.castRingHom _))
      (0:LocalResidue v) (fun _ => 0),zero_pow (by omega),zero_mul]


theorem cleared_disc_bound (x : Fin (n+1) → 𝓞 K) (hx : D.eval x ≠ 0) :
    orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) ≤
      archHeight (I.pairOfVector x hx) * (496:ℝ)^Module.finrank ℚ K := by
  let p := I.pairOfVector x hx
  have hd : (shortCurve p).Δ = algebraMap (𝓞 K) K (D.eval x) :=
    I.pairOfVector_discriminant x hx
  rw [←hd,←arch_product_eq_orderProduct (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (archDiscriminantRatio_le p) (archHeight_pos p).le)
  unfold archHeight archDiscriminantRatio
  rw [←Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro v _
  rw [←mul_pow]
  exact congrArg (· ^ v.mult) (mul_div_cancel₀ _ (archLocalHeight_pos p v).ne').symm

theorem cleared_bounds (w : Kˣ) (a : IntegralContent K) :
    ∃ B c₁ c₂ : ℝ, 0 < B ∧ 0 < c₁ ∧
      ∀ (Z : ℝ), 0 < Z → ∀ (p : Pair K) (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0),
        I.pairOfVector z hz = twistPair w p → quarticShellSlice a Z (archPairOf p) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (D.eval z))) ≤ B*Z ∧
          ∀ v : InfinitePlace K, c₁*Z^(1/(Module.finrank ℚ K:ℝ)) ≤ archLocalHeight (I.pairOfVector z hz) v ∧
            archLocalHeight (I.pairOfVector z hz) v ≤ c₂*Z^(1/(Module.finrank ℚ K:ℝ)) := by
  obtain ⟨C,hC,hbal⟩ := archRegion_balance (K:=K)
  obtain ⟨L,U,hL,hU,hlu⟩ := quarticRecordFactor_bounds w
  let t := 1/(Module.finrank ℚ K:ℝ)
  let A := (excessNorm a)^12
  have hA : 0 < A := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  have hcp := zero_lt_one.trans_le hC
  have hfactor := quarticRecordHeightFactor_pos w
  refine ⟨quarticRecordHeightFactor w*(A*2)*(496:ℝ)^Module.finrank ℚ K,
    L*(A^t/C),U*(C*(A*2)^t),by positivity,by positivity,?_⟩
  intro Z hZ p z hz hp hs
  have hlo : A*Z ≤ archPairHeight (archPairOf p) := hs.2.1
  have hhi : archPairHeight (archPairOf p) ≤ (A*2)*Z := by rw [mul_assoc]; exact hs.2.2.le
  constructor
  · apply (cleared_disc_bound I z hz).trans
    rw [hp,quarticRecordHeight_total,←archPairHeight_pair]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hfactor.le) (by positivity)).trans_eq ?_
    ring
  intro v
  obtain ⟨hl,hu⟩ := hbal _ hs.1 v
  obtain ⟨hl',hu'⟩ := hlu v
  have ht : 0 ≤ t := by unfold t; positivity
  have hlo' := Real.rpow_le_rpow (mul_pos hA hZ).le hlo ht
  have hhi' := Real.rpow_le_rpow (archPairHeight_nonneg _) hhi ht
  rw [Real.mul_rpow hA.le hZ.le] at hlo'
  rw [Real.mul_rpow (by positivity) hZ.le] at hhi'
  rw [placeHeight_pair] at hl hu
  rw [hp,quarticRecordHeight_twist]
  change L*(A^t/C)*Z^t ≤ (v (w:K))^6*archLocalHeight p v ∧
    (v (w:K))^6*archLocalHeight p v ≤ U*(C*(A*2)^t)*Z^t
  constructor
  · rw [mul_assoc,div_mul_eq_mul_div]
    apply mul_le_mul hl' _ (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hlo' hcp.le).trans hl
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul hu' (hu.trans (mul_le_mul_of_nonneg_left hhi' hcp.le))
      (archLocalHeight_pos _ _).le hU.le


def clearingFourUnit (u : 𝓞 K) (hu : (u:K) ≠ 0) : Kˣ :=
  Units.mk0 (24*(u:K)^2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))

def clearingFiveUnit (u : 𝓞 K) (hu : (u:K) ≠ 0) : Kˣ :=
  Units.mk0 (6*(u:K)^5) (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))

theorem cleared_pair_four (u : 𝓞 K) (hu : (u:K) ≠ 0) (y : Fin 20 → K)
    (z : Fin 20 → 𝓞 K) (hz : quadricDeltaStarData.eval z ≠ 0)
    (h : ∀ i, (z i:K) = (u:K) * y i)
    (p : Pair K) (hp : invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2) :
    quadricDeltaStarInvariantPair.pairOfVector z hz = twistPair (clearingFourUnit u hu ^ 2) p := by
  refine cleared_pair quadricDeltaStarInvariantPair u y z hz h p _ 2
    quadricInvariantPair_homogeneous.1 quadricInvariantPair_homogeneous.2 ?_ ?_
  · rw [←hp.1]
    simp only [clearingFourUnit,Units.val_mk0,invFour,Matrix.cons_val_zero]
    ring
  · rw [←hp.2]
    simp only [clearingFourUnit,Units.val_mk0,invFour,Matrix.cons_val_one,Matrix.cons_val_zero]
    ring

theorem cleared_pair_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (y : Fin 50 → K)
    (z : Fin 50 → 𝓞 K) (hz : (pfaffianScaledDiscriminantData hD).eval z ≠ 0)
    (h : ∀ i, (z i:K) = (u:K) * y i)
    (p : Pair K) (hp : invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2) :
    (pfaffianActualInvariantPair hD N₀).pairOfVector z hz = twistPair (clearingFiveUnit u hu ^ 2) p := by
  obtain ⟨hA,hB⟩ := pfaffianActualInvariantPair_homogeneous hD N₀
  refine cleared_pair (pfaffianActualInvariantPair hD N₀) u y z hz h p _ 5 hA hB ?_ ?_
  · rw [←hp.1]
    simp only [clearingFiveUnit,Units.val_mk0,invFive,Matrix.cons_val_zero]
    ring
  · rw [←hp.2]
    simp only [clearingFiveUnit,Units.val_mk0,invFive,Matrix.cons_val_one,Matrix.cons_val_zero]
    ring


theorem bad_support (z : Fin (n+1) → 𝓞 K) :
    idealPrimeSupport (D.badIdeal z) ⊆ coeffSupport (algebraMap (𝓞 K) K (D.eval z)) := by
  intro v hv
  have h := (mem_idealPrimeSupport _ _).mp hv
  rw [D.badIdeal_multiplicity] at h
  have h' := (Nat.pos_of_ne_zero h).trans_le (D.badOrder_le z v)
  exact (mem_coeffSupport _ _).mpr (by omega)

theorem forced_bad (k : ℕ) (hk : 0 < k)
    (hA : I.A.IsHomogeneous (4*k)) (hB : I.B.IsHomogeneous (6*k))
    (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0)
    (v : FinitePrime K) (hv : ∀ i, residueMap v (z i) = 0) :
    v ∈ idealPrimeSupport (D.badIdeal z) := by
  have hs := cleared_singular I k hk hA hB z v hv
  have h := (globalInteger_mem_primePower_iff v (D.eval z) hz 1).mp (by
    rw [pow_one]
    apply (residueMap_eq_zero v _).mp
    change residueMap v (MvPolynomial.eval z (D.poly _)) = 0
    rw [D.eval_map]
    exact hs.1)
  apply (mem_idealPrimeSupport _ _).mpr
  rw [D.badIdeal_multiplicity,badOrder,ite_eq_left (Or.inr hs)]
  omega

theorem bad_smooth (z : Fin (n+1) → 𝓞 K)
    (v : FinitePrime K) (hv : v ∈ coeffSupport (algebraMap (𝓞 K) K (D.eval z)))
    (hb : v ∉ idealPrimeSupport (D.badIdeal z)) :
    D.eval (fun i => residueMap v (z i)) = 0 ∧ ¬ D.singular (fun i => residueMap v (z i)) := by
  have hn := (mem_coeffSupport _ _).mp hv
  have h₀ := globalInteger_coeffOrder_nonneg v (D.eval z)
  refine ⟨?_,fun hs => ?_⟩
  · unfold HomogeneousDiscriminant.eval
    rw [←D.eval_map]
    by_contra h
    exact hn (globalInteger_coeffOrder_zero_of_residue v _ h)
  apply hb
  apply (mem_idealPrimeSupport _ _).mpr
  rw [D.badIdeal_multiplicity,badOrder,ite_eq_left (Or.inr hs)]
  omega

end SelmerRank.HigherRecord
