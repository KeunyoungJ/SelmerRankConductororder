import SelmerRank.QuarticRecordClearing

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField MatrixGroups Topology ENNReal Pointwise nonZeroDivisors


section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

def quarticArchClear (d : K) (r : QuarticArchSpace K) : QuarticArchSpace K :=
  fun v => (r v).scaleCoeffs (algebraMap K v.Completion d)

theorem quarticArchClear_injective {d : K} (hd : d ≠ 0) :
    Function.Injective (quarticArchClear d) := by
  intro r r' he
  funext v
  have hn : algebraMap K v.Completion d ≠ 0 := (map_ne_zero _).mpr hd
  have hu := congrArg (fun y : BinaryQuartic v.Completion =>
    y.scaleCoeffs (algebraMap K v.Completion d)⁻¹) (congrFun he v)
  simpa only [quarticArchClear,BinaryQuartic.scaleCoeffs_mul,inv_mul_cancel₀ hn,
    BinaryQuartic.scaleCoeffs_one] using hu

theorem quarticArchClear_action (d : K) (g : QuarticArchGroup K) (r : QuarticArchSpace K) :
    quarticArchClear d (g • r) = g • (quarticArchClear d r) := by
  funext v
  exact ((r v).scaleCoeffs_transform _ (quarticProjectiveRepresentative (g v).unop).val).symm

theorem QuarticRecordClearing.arch (c : QuarticRecordClearing q S) (f : QuarticTwistedPoint q) :
    quarticArchEmbedding (integralQuartic (c.point f)) =
      quarticArchClear (c.d:K) (quarticArchEmbedding f.val) := by
  rw [c.clear]
  funext v
  exact BinaryQuartic.map_scaleCoeffs _ _ _

/-- A fixed representative for one global orbit works simultaneously for
every window translate and every sign or section label at the given scale.
Orbits disjoint from the windows may use their original representative. -/
theorem QuarticRecordClearing.representative (c : QuarticRecordClearing q S)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (y : QuarticArchSpace K) (hy : ∀ v, (y v).nonsingular) :
    ∃ (r : QuarticArchSpace K) (u : QuarticArchGroup K), (∀ v, (r v).nonsingular) ∧
      y = u • r ∧ ∀ (f : QuarticTwistedPoint q) (g : QuarticArchGroup K),
        QuarticTailWindow a Z hZ g f.val →
        quarticArchEmbedding (integralQuartic (c.point f)) ∈ MulAction.orbit (quarticArchArithmeticGroup K) y →
        ∃ k ∈ quarticArchSmallWindow K, quarticArchEmbedding (integralQuartic (c.point f)) = g • (k • r) := by
  let d := (c.d:K)
  have hrep (f : QuarticTwistedPoint q) (g : QuarticArchGroup K) (hw : QuarticTailWindow a Z hZ g f.val)
      (ho : quarticArchEmbedding (integralQuartic (c.point f)) ∈ MulAction.orbit (quarticArchArithmeticGroup K) y) :
      ∃ (r : QuarticArchSpace K) (u : QuarticArchGroup K), QuarticTailSection Z hZ r ∧
        y = u • quarticArchClear d r ∧ ∃ k ∈ quarticArchSmallWindow K,
          quarticArchEmbedding (integralQuartic (c.point f)) = g • (k • quarticArchClear d r) := by
    obtain ⟨r,hr,k,hk,he⟩ := hw.section
    obtain ⟨γ,hγ⟩ := ho
    have he' : quarticArchEmbedding (integralQuartic (c.point f)) = g • (k • quarticArchClear d r) := by
      rw [c.arch,he,quarticArchClear_action,quarticArchClear_action]
    refine ⟨r,γ.val⁻¹ * (g*k),hr,?_,k,hk,he'⟩
    change γ.val • y = _ at hγ
    rw [mul_smul,mul_smul,←he',←hγ,inv_smul_smul]
  by_cases h : ∃ r u, QuarticTailSection Z hZ r ∧ y = (u : QuarticArchGroup K) • quarticArchClear d r
  · obtain ⟨r,u,hr,hu⟩ := h
    refine ⟨quarticArchClear d r,u,?_,hu,?_⟩
    · intro v
      let G := quarticProjectiveRepresentative (u v).unop
      apply ((quarticArchClear d r v).normalized_transform G.val G.det_ne_zero).2.2.mp
      change ((u • quarticArchClear d r) v).nonsingular
      rw [←hu]
      exact hy v
    intro f g hw ho
    obtain ⟨t,w,ht,hw',k,hk,hk'⟩ := hrep f g hw ho
    have he : (w⁻¹ * u) • r = t := by
      apply quarticArchClear_injective c.hd
      rw [quarticArchClear_action,mul_smul,←hu,hw',inv_smul_smul]
    rw [←hr.unique ht he] at hk'
    exact ⟨k,hk,hk'⟩
  · refine ⟨y,1,hy,(one_smul _ _).symm,?_⟩
    intro f g hw ho
    obtain ⟨t,w,ht,hw',_⟩ := hrep f g hw ho
    exact (h ⟨t,w,ht,hw'⟩).elim

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

def QuarticRecordClearing.factor (c : QuarticRecordClearing q S) : Kˣ :=
  Units.mk0 ((6:K)^2 * (c.d:K)) (mul_ne_zero (by norm_num) c.hd)

theorem QuarticRecordClearing.pair (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) :
    quarticClearedPair ⟨c.point f,c.ne f hf⟩ = twistPair c.factor (quarticNormalizedPair f.val hf) := by
  apply Subtype.ext
  change (quarticDeltaStarInvariantPair.pairOfVector _ _).val = _
  rw [integralQuartic_cleared_pair,c.clear]
  simp only [twistPair,factor,Units.val_mk0,quarticNormalizedPair,BinaryQuartic.normalizedA,
    BinaryQuartic.normalizedB,(f.val.scaleCoeffs_IJ _).1,(f.val.scaleCoeffs_IJ _).2]
  congr 1 <;> ring

omit [NumberField K] in
theorem quarticRecordHeight_twist (u : Kˣ) (p : Pair K) (v : InfinitePlace K) :
    archLocalHeight (twistPair u p) v = (v (u:K))^6 * archLocalHeight p v := by
  simp only [archLocalHeight,twistPair,map_mul,map_pow,mul_pow]
  norm_num [← pow_mul]
  rw [mul_max_of_nonneg _ _ (by positivity)]

def quarticRecordHeightFactor (u : Kˣ) : ℝ :=
  ∏ v : InfinitePlace K, ((v (u:K))^6)^v.mult

theorem quarticRecordHeightFactor_pos (u : Kˣ) : 0 < quarticRecordHeightFactor u :=
  Finset.prod_pos fun _ _ => pow_pos (pow_pos (InfinitePlace.pos_iff.mpr u.ne_zero) _) _

theorem quarticRecordHeight_total (u : Kˣ) (p : Pair K) :
    archHeight (twistPair u p) = quarticRecordHeightFactor u * archHeight p := by
  change (∏ v : InfinitePlace K, (archLocalHeight (twistPair u p) v)^v.mult) =
    _ * (∏ v : InfinitePlace K, (archLocalHeight p v)^v.mult)
  simp only [quarticRecordHeight_twist,mul_pow,Finset.prod_mul_distrib,quarticRecordHeightFactor]

theorem quarticClearedDisc_bound (x : Fin 5 → 𝓞 K) (hx : quarticDeltaStarData.eval x ≠ 0) :
    orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval x))) ≤
      archHeight (quarticClearedPair ⟨x,hx⟩) * (496:ℝ)^Module.finrank ℚ K := by
  let p := quarticClearedPair ⟨x,hx⟩
  have hd : (shortCurve p).Δ = algebraMap (𝓞 K) K (quarticDeltaStarData.eval x) :=
    quarticDeltaStarInvariantPair.pairOfVector_discriminant x hx
  rw [←hd,←arch_product_eq_orderProduct (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (archDiscriminantRatio_le p) (archHeight_pos p).le)
  unfold archHeight archDiscriminantRatio
  rw [←Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro v _
  rw [←mul_pow]
  exact congrArg (· ^ v.mult) (mul_div_cancel₀ _ (archLocalHeight_pos p v).ne').symm

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

theorem quarticRecordFactor_bounds (u : Kˣ) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ v : InfinitePlace K,
      L ≤ (v (u:K))^6 ∧ (v (u:K))^6 ≤ U := by
  let b := fun v : InfinitePlace K => (v (u:K))^6
  have hb (v) : 0 < b v := pow_pos (InfinitePlace.pos_iff.mpr u.ne_zero) _
  obtain ⟨v,hv⟩ := Finite.exists_min b
  obtain ⟨w,hw⟩ := Finite.exists_max b
  exact ⟨b v,b w,hb v,hb w,fun i => ⟨hv i,hw i⟩⟩

theorem QuarticRecordClearing.bounds (c : QuarticRecordClearing q S) (a : IntegralContent K) :
    ∃ B c₁ c₂ : ℝ, 0 < B ∧ 0 < c₁ ∧
      ∀ (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (f : QuarticTwistedPoint q)
        (hw : QuarticTailWindow a Z hZ g f.val),
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f)))) ≤ B*Z ∧
        ∀ v : InfinitePlace K,
          c₁*Z^(1/(Module.finrank ℚ K:ℝ)) ≤ archLocalHeight
            (quarticClearedPair ⟨c.point f,c.ne f hw.nonsingular⟩) v ∧
          archLocalHeight (quarticClearedPair ⟨c.point f,c.ne f hw.nonsingular⟩) v ≤
            c₂*Z^(1/(Module.finrank ℚ K:ℝ)) := by
  obtain ⟨C,hC,hbal⟩ := archRegion_balance (K:=K)
  obtain ⟨L,U,hL,hU,hlu⟩ := quarticRecordFactor_bounds c.factor
  let t := 1/(Module.finrank ℚ K:ℝ)
  let A := (excessNorm a)^12
  have hA : 0 < A := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  have hcp := zero_lt_one.trans_le hC
  have hfactor := quarticRecordHeightFactor_pos c.factor
  refine ⟨quarticRecordHeightFactor c.factor*(A*2)*(496:ℝ)^Module.finrank ℚ K,
    L*(A^t/C),U*(C*(A*2)^t),by positivity,by positivity,?_⟩
  intro Z hZ g f hw
  let p := quarticNormalizedPair f.val hw.nonsingular
  have hs : quarticShellSlice a Z (archPairOf p) := hw.slice
  have hlo : A*Z ≤ archPairHeight (archPairOf p) := hs.2.1
  have hhi : archPairHeight (archPairOf p) ≤ (A*2)*Z := by rw [mul_assoc]; exact hs.2.2.le
  constructor
  · apply (quarticClearedDisc_bound _ (c.ne f hw.nonsingular)).trans
    rw [c.pair,quarticRecordHeight_total,←archPairHeight_pair]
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
  rw [c.pair,quarticRecordHeight_twist]
  change L*(A^t/C)*Z^t ≤ (v (c.factor:K))^6*archLocalHeight p v ∧
    (v (c.factor:K))^6*archLocalHeight p v ≤ U*(C*(A*2)^t)*Z^t
  constructor
  · rw [mul_assoc,div_mul_eq_mul_div]
    apply mul_le_mul hl' _ (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hlo' hcp.le).trans hl
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul hu' (hu.trans (mul_le_mul_of_nonneg_left hhi' hcp.le))
      (archLocalHeight_pos _ _).le hU.le

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

theorem QuarticRecordClearing.coeff (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (i : Fin 5) :
    (c.point f i:K) = (c.d:K)*f.val.coeffs i := by
  have h := congrArg (fun x : BinaryQuartic K => x.coeffs i) (c.clear f)
  simpa only [integralQuartic,BinaryQuartic.coeffs_ofCoeffs,BinaryQuartic.scaleCoeffs_coeffs] using h

theorem QuarticRecordClearing.large_box (c : QuarticRecordClearing q S)
    (R ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z₀ : ℝ, ∀ Z ≥ Z₀, 0 < Z → ∀ f : QuarticTwistedPoint q,
      (∀ i, ‖quarticMixedCoeffs f.val i‖ ≤ R * Z^(quarticBoxExponent K (ρ/2))) →
      ∀ i, c.point f i ∈ integralArchBox (Z^(quarticBoxExponent K ρ)) := by
  let t := ρ/(2*(Module.finrank ℚ K:ℝ))
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ht : 0 < t := by unfold t; positivity
  have he : quarticBoxExponent K ρ = t + quarticBoxExponent K (ρ/2) := by
    unfold quarticBoxExponent t
    ring
  obtain ⟨Z₀,h⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop (‖mixedEmbedding K (c.d:K)‖ * R)))
  refine ⟨Z₀,?_⟩
  intro Z hZ hZ' f hf i
  change ‖mixedEmbedding K (c.point f i:K)‖ ≤ _
  rw [c.coeff,map_mul,he,Real.rpow_add hZ']
  apply (norm_mul_le _ _).trans
  refine (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h Z hZ) (by positivity)

theorem QuarticRecordClearing.representatives (c : QuarticRecordClearing q S)
    (A : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (a b B c₁ c₂ T : ℝ) :
    ∃ (r : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T → QuarticArchSpace K)
      (u : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T → QuarticArchGroup K),
      (∀ o v, (r o v).nonsingular) ∧
      (∀ o, quarticArchEmbedding (integralQuartic o.out.val.val) = u o • r o) ∧
      ∀ (f : QuarticTwistedPoint q) (g : QuarticArchGroup K) (hw : QuarticTailWindow A Z hZ g f.val)
        (hs : quarticSmallBadTailCondition ⟨c.point f,c.ne f hw.nonsingular⟩ Z a b B c₁ c₂ T),
        let o : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T :=
          Quotient.mk _ ⟨⟨c.point f,c.ne f hw.nonsingular⟩,hs⟩
        ∃ k ∈ quarticArchSmallWindow K, quarticArchEmbedding (integralQuartic (c.point f)) = g • (k • r o) := by
  let O := QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T
  have hy (o : O) (v : InfinitePlace K) :
      (quarticArchEmbedding (integralQuartic o.out.val.val) v).nonsingular :=
    (BinaryQuartic.map_nonsingular _ _).mpr (integralQuartic_disc_ne_zero _ o.out.val.property)
  choose r u h using fun o : O => c.representative A Z hZ _ (hy o)
  refine ⟨r,u,fun o => (h o).1,fun o => (h o).2.1,?_⟩
  intro f g hw hs o
  apply (h o).2.2 f g hw
  rw [quarticArchArithmetic_orbit_iff]
  exact Quotient.exact (Quotient.out_eq o).symm

end SelmerRank
end
