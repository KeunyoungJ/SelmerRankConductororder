import SelmerRank.SmoothProjectiveStabilizers
import SelmerRank.CubicBadCosetProduct
import SelmerRank.RepresentationCosetProductBound
import SelmerRank.CubicBodyBounds
import SelmerRank.CubicArchFlex
import SelmerRank.QuarticClearedRepresentatives
import SelmerRank.HomogeneousLineWitness
/-! Cubic body tail. `CubicRecordClearing` records the common denominator.
The bad-prime estimates enter `cubicBodyTail_lintegral_bound`. The local fiber
estimates starting at `cubicFiberSmooth` are combined with this bound in
`cubicBodyTail_rational_bound`. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Filter
open SelmerRank.HomogeneousDiscriminant SelmerRank.CubicSiegel
open scoped Classical NumberField ENNReal Pointwise nonZeroDivisors

namespace SelmerRank.CubicPoint
variable {K : Type} [Field K] [NumberField K]
variable {q : CubicAdelicClass K} {S : Finset (FinitePrime K)}

theorem cubicCoefficientIdeal_common_denominator (q : CubicAdelicClass K) :
    ∃ d : 𝓞 K,d≠0 ∧
      ∀ (i : Fin 10) (a : K),a∈(cubicCoefficientIdeal q i).val→
        ∃ b : 𝓞 K,(b:K)=(d:K)*a := by
  choose d hd h using fun i : Fin 10=>(cubicCoefficientIdeal q i).val.isFractional
  let D := ∏ i,d i
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun i _=>nonZeroDivisors.ne_zero (hd i)),?_⟩
  intro i a ha
  obtain ⟨b,hb⟩ := h i a ha
  let t := ∏ j ∈ Finset.univ.erase i,d j
  have he : t*d i=D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨t*b,?_⟩
  change algebraMap (𝓞 K) K (t*b)=algebraMap (𝓞 K) K D*a
  rw [map_mul,←he,map_mul,mul_assoc]
  exact congrArg (algebraMap (𝓞 K) K t * ·) hb

structure CubicRecordClearing (q : CubicAdelicClass K) (S : Finset (FinitePrime K)) where
  d : 𝓞 K
  hd : (d:K) ≠ 0
  hS : ∀ v ∈ S, 1 ≤ coeffOrder v (d:K)
  point : CubicBodyPoint q → Fin 10 → 𝓞 K
  coeff : ∀ f i, (point f i:K) = (d:K) * f.val.coordinates i

theorem cubicRecordClearing_exists (q : CubicAdelicClass K) (S E : Finset (FinitePrime K)) :
    ∃ c : CubicRecordClearing q S, ∀ f v, v ∈ E →
      ternaryCubicDeltaStarData.singular (fun i => residueMap v (c.point f i)) := by
  obtain ⟨d,hd,h⟩ := cubicCoefficientIdeal_common_denominator q
  choose a ha ha' using fun v : FinitePrime K => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let t := ∏ v ∈ S ∪ E, a v
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => ha' v)
  have htd : ((t*d:𝓞 K):K) ≠ 0 := fun h => (mul_ne_zero ht hd) (RingOfIntegers.coe_injective h)
  have hm (f : CubicBodyPoint q) := (cubicNormalizedVector_integral_iff q f.val.coordinates).mp
    ((cubicNormalizedBeta_integral_iff q f.val).mp f.property)
  choose x hx using fun (f : CubicBodyPoint q) (i : Fin 10) => h i _ (hm f i)
  refine ⟨⟨t*d,htd,?_,fun f i => t*x f i,?_⟩,?_⟩
  · intro v hv
    have hvt : t*d ∈ v.asIdeal := by
      have hu : a v ∣ t := Finset.dvd_prod_of_mem a (Finset.mem_union_left _ hv)
      exact Ideal.mem_of_dvd _ (hu.trans (dvd_mul_right _ _)) (ha v)
    have hj := (v.valuation_lt_one_iff_mem (K:=K) (r:=t*d)).mpr hvt
    rw [valuation_eq_exp_coeffOrder v htd,←WithZero.exp_zero,WithZero.exp_lt_exp] at hj
    omega
  · intro f i
    change algebraMap (𝓞 K) K (t*x f i) = algebraMap (𝓞 K) K (t*d) * f.val.coordinates i
    rw [map_mul,map_mul,mul_assoc]
    exact congrArg ((t:K)*·) (hx f i)

  · intro f v hv
    have hu : a v ∣ t := Finset.dvd_prod_of_mem a (Finset.mem_union_right _ hv)
    have hz (i : Fin 10) : residueMap v (t*x f i) = 0 :=
      (residueMap_eq_zero v _).mpr (Ideal.mem_of_dvd _ (hu.trans (dvd_mul_right _ _)) (ha v))
    change ternaryCubicDeltaStarData.singular (fun i => residueMap v (t*x f i))
    rw [show (fun i => residueMap v (t*x f i)) = (fun i => (0:LocalResidue v)*residueMap v (x f i))
      from funext (fun i => (hz i).trans (zero_mul _).symm)]
    apply ternaryCubicExplicitInvariantPair.singular_of_zero_invariants
    · rw [(ternaryCubicExplicitInvariant_eval _).1,ternaryCubic_c4_scale,zero_pow (by decide),zero_mul,mul_zero]
    · rw [(ternaryCubicExplicitInvariant_eval _).2,ternaryCubic_c6_scale,zero_pow (by decide),zero_mul,mul_zero]

namespace CubicRecordClearing
variable (c : CubicRecordClearing q S)

theorem injective : Function.Injective c.point := by
  intro f g h
  apply Subtype.ext
  have he : f.val.coordinates = g.val.coordinates := by
    funext i
    exact mul_left_cancel₀ c.hd ((c.coeff f i).symm.trans (by rw [h,c.coeff]))
  rw [←TernaryCubic.ofCoordinates_coordinates f.val,←TernaryCubic.ofCoordinates_coordinates g.val,he]

theorem eval (f : CubicBodyPoint q) :
    algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval (c.point f)) =
      (c.d:K)^12 * ternaryCubicDeltaStarData.eval f.val.coordinates := by
  unfold HomogeneousDiscriminant.eval
  rw [ternaryCubicDeltaStarData.eval_map]
  have he : (fun i => algebraMap (𝓞 K) K (c.point f i)) =
      (fun i => (c.d:K)*f.val.coordinates i) := funext (c.coeff f)
  rw [he,homogeneous_evaluation_scale ternaryCubicDeltaStarData.poly_homogeneous]

theorem ne (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0) :
    ternaryCubicDeltaStarData.eval (c.point f) ≠ 0 := by
  intro h
  have he := c.eval f
  rw [h,map_zero,ternaryCubicDeltaStar_eval] at he
  exact mul_ne_zero (pow_ne_zero 12 c.hd) (mul_ne_zero (by norm_num) hf) he.symm

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)

include hInv in
theorem order (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0)
    (v : FinitePrime K) :
    coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval (c.point f))) =
      12*coeffOrder v (c.d:K) + localNatOrder v (ternaryCubicDeltaStarData.eval (cubicBodyVector q f v)) := by
  have hn : ternaryCubicDeltaStarData.eval f.val.coordinates ≠ 0 := by
    rw [ternaryCubicDeltaStar_eval]
    exact mul_ne_zero (by norm_num) hf
  have h := localNatOrder_val v _ ((cubicBodyVector_record q f hInv hf).1 v)
  rw [cubicBodyVector_delta q f v (hInv v),localValuation_algebraMap_exp v hn,residueThreshold,
    WithZero.exp_injective.eq_iff] at h
  rw [c.eval,coeffOrder_mul v (pow_ne_zero 12 c.hd) hn,coeffOrder_pow v c.hd]
  omega

include hInv in
theorem order_le (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0) (v : FinitePrime K) :
    localNatOrder v (ternaryCubicDeltaStarData.eval (cubicBodyVector q f v)) ≤
      (coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval (c.point f)))).toNat := by
  rw [c.order hInv f hf v]
  have h : 0 ≤ coeffOrder v (c.d:K) := globalInteger_coeffOrder_nonneg v c.d
  omega

include hInv in
theorem active_subset (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0) :
    ternaryCubicDeltaStarData.activePrimes S (cubicBodyVector q f) ⊆
      ternaryCubicDeltaStarData.activePrimes S (diagonalVector (c.point f)) := by
  let D := ternaryCubicDeltaStarData
  intro v hv
  obtain ⟨he,hv⟩ := (D.activePrimes_mem S _ ((cubicBodyVector_record q f hInv hf).2) v).mp hv
  apply (D.activePrimes_mem S _ (D.diagonalVector_deep_finite _ (c.ne f hf)) v).mpr
  refine ⟨(localResidueIdeal_iff v 2 _).mpr (Or.inr ?_),hv⟩
  rw [D.diagonalVector_order _ (c.ne f hf)]
  exact (((localResidueIdeal_iff v 2 _).mp he).resolve_left ((cubicBodyVector_record q f hInv hf).1 v)).trans
    (c.order_le hInv f hf v)

include hInv in
theorem selected_le (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0) :
    let D := ternaryCubicDeltaStarData
    let V := cubicBodyVector q f
    ((D.selectedIdeal S V (D.activePrimes S V)).val.absNorm : ℝ) ≤
      (D.squareDiscIdeal (c.point f)).absNorm := by
  intro D V
  let T := D.activePrimes S V
  let X := diagonalVector (c.point f)
  let U := D.exceptionalPlaces K
  let T' := D.activePrimes U X
  rw [←D.diagonalVector_full_selectedIdeal _ (c.ne f hf)]
  change ((idealOfOrders (D.selectedOrder S V T)).absNorm:ℝ) ≤
    (idealOfOrders (D.selectedOrder U X T')).absNorm
  rw [idealOfOrders_norm _ (D.selectedOrder_cofinite S V T),
    idealOfOrders_norm _ (D.selectedOrder_cofinite U X T')]
  apply orderProduct_mono
  · exact (D.selectedOrder_cofinite S V T).mono fun _ hv => by rw [hv]; rfl
  · exact (D.selectedOrder_cofinite U X T').mono fun _ hv => by rw [hv]; rfl
  intro v
  rw [D.diagonalVector_full_selectedOrder U _ (c.ne f hf)]
  unfold selectedOrder
  split
  · rename_i h
    have he : 2 ≤ (coeffOrder v (algebraMap (𝓞 K) K (D.eval (c.point f)))).toNat := by
      rcases Finset.mem_union.mp h with hv | hv
      · rw [c.order hInv f hf v]
        have := c.hS v hv
        omega
      · have hv' := (D.activePrimes_mem S _ ((cubicBodyVector_record q f hInv hf).2) v).mp hv
        exact (((localResidueIdeal_iff v 2 _).mp hv'.1).resolve_left
          ((cubicBodyVector_record q f hInv hf).1 v)).trans (c.order_le hInv f hf v)
    rw [ite_eq_left (Or.inr he)]
    exact_mod_cast c.order_le hInv f hf v
  · positivity

theorem large_box
    (R ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z₀ : ℝ, ∀ Z ≥ Z₀, 0 < Z → ∀ f : CubicBodyPoint q,
      (∀ i, ‖cubicMixedCoeffs f.val i‖ ≤ R * Z^(cubicBoxExponent K (ρ/2))) →
      ∀ i, c.point f i ∈ integralArchBox (Z^(cubicBoxExponent K ρ)) := by
  let t := ρ/(2*(Module.finrank ℚ K:ℝ))
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ht : 0 < t := by unfold t; positivity
  have he : cubicBoxExponent K ρ = t + cubicBoxExponent K (ρ/2) := by
    unfold cubicBoxExponent t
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


def factor : Kˣ := Units.mk0 ((6*(c.d:K))^2) (pow_ne_zero _ (mul_ne_zero (by norm_num) c.hd))

theorem pair (f : CubicBodyPoint q) (hf : ternaryCubicDiscriminant f.val.coordinates ≠ 0) :
    ternaryCubicExplicitInvariantPair.pairOfVector (c.point f) (c.ne f hf) =
      twistPair c.factor (cubicNormalizedPair f.val hf) := by
  have he : (fun i => algebraMap (𝓞 K) K (c.point f i)) =
      (fun i => (c.d:K)*f.val.coordinates i) := funext (c.coeff f)
  apply Subtype.ext
  simp only [IntegralInvariantDiscriminant.pairOfVector,he,twistPair,factor,Units.val_mk0,
    cubicNormalizedPair,(ternaryCubicExplicitInvariant_eval _).1,(ternaryCubicExplicitInvariant_eval _).2,
    ternaryCubic_c4_scale,ternaryCubic_c6_scale]
  congr 1 <;> ring

open QuarticPoint

theorem cubicClearedDisc_bound (x : Fin 10 → 𝓞 K) (hx : ternaryCubicDeltaStarData.eval x ≠ 0) :
    orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval x))) ≤
      archHeight (ternaryCubicExplicitInvariantPair.pairOfVector x hx) * (496:ℝ)^Module.finrank ℚ K := by
  let p := ternaryCubicExplicitInvariantPair.pairOfVector x hx
  have hd : (shortCurve p).Δ = algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval x) :=
    ternaryCubicExplicitInvariantPair.pairOfVector_discriminant x hx
  rw [←hd,←arch_product_eq_orderProduct (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (archDiscriminantRatio_le p) (archHeight_pos p).le)
  unfold archHeight archDiscriminantRatio
  rw [←Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro v _
  rw [←mul_pow]
  exact congrArg (· ^ v.mult) (mul_div_cancel₀ _ (archLocalHeight_pos p v).ne').symm

theorem bounds (a : IntegralContent K) :
    ∃ B c₁ c₂ : ℝ, 0 < B ∧ 0 < c₁ ∧
      ∀ (Z : ℝ) (_hZ : 0 < Z) (f : CubicBodyPoint q)
        (hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0),
        quarticShellSlice a Z (archPairOf (cubicNormalizedPair f.val hd)) →
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval (c.point f)))) ≤ B*Z ∧
        ∀ v : InfinitePlace K,
          c₁*Z^(1/(Module.finrank ℚ K:ℝ)) ≤ archLocalHeight
            (ternaryCubicExplicitInvariantPair.pairOfVector (c.point f) (c.ne f hd)) v ∧
          archLocalHeight (ternaryCubicExplicitInvariantPair.pairOfVector (c.point f) (c.ne f hd)) v ≤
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
  intro Z hZ f hd hs
  let p := cubicNormalizedPair f.val hd
  have hlo : A*Z ≤ archPairHeight (archPairOf p) := hs.2.1
  have hhi : archPairHeight (archPairOf p) ≤ (A*2)*Z := by rw [mul_assoc]; exact hs.2.2.le
  constructor
  · apply (cubicClearedDisc_bound _ (c.ne f hd)).trans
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


include hInv in
theorem cost (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : CubicBodyPoint q), ternaryCubicDiscriminant f.val.coordinates ≠ 0 → ∀ Z : ℝ,
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval (c.point f)))) ≤ Z →
      (3:ℝ)^(ternaryCubicDeltaStarData.activePrimes S (cubicBodyVector q f)).card ≤ C*Z^ε := by
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) ε hε
  refine ⟨C,hC,?_⟩
  intro f hf Z hZ
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Finset.card_le_card (c.active_subset hInv f hf))).trans ?_
  exact (h _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (primeSetNorm_pos _).le ((ternaryCubicDeltaStarData.diagonalVector_active_norm S _ (c.ne f hf)).trans hZ)
    hε.le) hC.le)

end CubicRecordClearing


open QuarticPoint

variable {P D : Type} (a : IntegralContent K) (c : CubicRecordClearing q S)
variable (k : ℕ) (Ω : (P × (Fin 10 → mixedSpace K)) × D → Prop)

def cubicBodyError (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P)
    (q : CubicAdelicClass K) (S : Finset (FinitePrime K)) (Y : ℝ) (f : CubicBodyPoint q) : ℝ≥0∞ :=
  ENNReal.ofReal |cubicBodyFull a S k Ω u t q f - cubicBodyTruncated a S k Ω u t q Y f|

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hS : quarticWeightExceptionalPlaces a ⊆ S)

include hInv hs hS in
theorem CubicRecordClearing.weight_support
    (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P) (hu : ∀ l, |u l| ≤ 1)
    (Y : ℝ) (f : CubicBodyPoint q) (hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0)
    (he : cubicBodyError a k Ω u t q S Y f ≠ 0) :
    Y < ((ternaryCubicDeltaStarData.squareDiscIdeal (c.point f)).absNorm:ℝ) := by
  apply lt_of_not_ge
  intro h
  have hh := (cubicBodyPoint_error a S k Ω u t q hInv hs hS hu Y f hd).2
    ((c.selected_le hInv f hd).trans h)
  exact he (by rw [cubicBodyError,hh,abs_zero,ENNReal.ofReal_zero])

include c hInv hs hS in
theorem CubicRecordClearing.weight_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z > 0, ∀ (f : CubicBodyPoint q)
      (hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0),
      quarticShellSlice a Z (archPairOf (cubicNormalizedPair f.val hd)) →
      ∀ (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P), (∀ l, |u l| ≤ 1) →
      ∀ Y, cubicBodyError a k Ω u t q S Y f ≤ ENNReal.ofReal (C*Z^ε) := by
  obtain ⟨B,_,_,hB,_,hdisc⟩ := c.bounds a
  obtain ⟨C,hC,hcost⟩ := c.cost hInv ε hε
  refine ⟨C*B^ε,by positivity,?_⟩
  intro Z hZ f hd hp u t hu Y
  have ht := hcost f hd (B*Z) (hdisc Z hZ f hd hp).1
  rw [Real.mul_rpow hB.le hZ.le,←mul_assoc] at ht
  exact ENNReal.ofReal_le_ofReal ((cubicBodyPoint_error a S k Ω u t q hInv hs hS hu Y f hd).1.trans ht)

theorem CubicRecordClearing.largeBad_count
    (β : BetaDomain (cubicAdelicNormalizedBeta q)) (W : Set (CubicArchGroup K))
    (hW : IsCompact W) (H b ρ : ℝ) (hH : 0 < H) (hb : 0 < b) (hb' : b < 1/36)
    (hρ : 0 < ρ) (hρ' : 20*ρ < b/96) :
    ∃ M Z₀ : ℝ, 0 < M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      ∀ g ∈ β.body (cubicBodyCutoff K Z ρ), ∀ A : Finset (CubicBodyPoint q),
      (∀ f ∈ A, WindowSupport W H Z g f.val ∧ ternaryCubicDiscriminant f.val.coordinates ≠ 0 ∧
        Z^b < ((ternaryCubicDeltaStarData.badIdeal (c.point f)).val.absNorm:ℝ)) →
      (A.card:ℝ) ≤ M*Z^(5/6-b/96) := by
  obtain ⟨R,_,hbox⟩ := cubicBetaBody_box q β W hW H hH
  obtain ⟨M,Z₁,hM,hZ₁,hpt⟩ := ternaryCubic_largeBadIdeal_point_bound (K:=K) b (2*ρ) hb hb'
    (by positivity) (by linarith)
  obtain ⟨Z₂,hclear⟩ := c.large_box R (2*ρ) (by positivity)
  refine ⟨M,max Z₁ Z₂,hM,hZ₁.trans (le_max_left _ _),?_⟩
  intro Z hZ g hg A hA
  have hZ' : 1 ≤ Z := by linarith [hZ₁.trans ((le_max_left _ _).trans hZ)]
  have hz := zero_lt_one.trans_le hZ'
  let L := ternaryCubicDeltaStarData.largeBadIdealBox (K:=K) (Z^(cubicBoxExponent K (2*ρ))) (Z^b)
  have hL : L.Finite := by
    apply (Set.Finite.pi' (fun _ : Fin 10 => integralArchBox_finite (K:=K) (Z^(cubicBoxExponent K (2*ρ))) (by positivity))).subset
    exact fun x hx => hx.1
  have hle : A.image c.point ⊆ hL.toFinset := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hw,hd,hl⟩ := hA f hf
    refine hL.mem_toFinset.mpr ⟨hclear Z ((le_max_right _ _).trans hZ) hz f ?_,c.ne f hd,hl⟩
    rw [show 2*ρ/2=ρ by ring]
    exact hbox Z ρ hZ' g hg _ hw
  have hc := Finset.card_le_card hle
  rw [Finset.card_image_of_injective _ c.injective,←Set.ncard_eq_toFinset_card _ hL] at hc
  exact (show (A.card:ℝ) ≤ (L.ncard:ℝ) by exact_mod_cast hc).trans (hpt Z ((le_max_left _ _).trans hZ))


include hInv hs hS in
theorem CubicRecordClearing.largeBad_weighted
    (β : BetaDomain (cubicAdelicNormalizedBeta q)) (W : Set (CubicArchGroup K))
    (hW : IsCompact W) (H b ρ : ℝ) (hH : 0 < H) (hb : 0 < b) (hb' : b < 1/36)
    (hρ : 0 < ρ) (hρ' : 20*ρ < b/96) :
    ∃ M Z₀ : ℝ, 0 < M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, ∀ Y : ℝ,
      ∀ (A : CubicArchGroup K → Finset (CubicBodyPoint q))
        (u : CubicArchGroup K → CubicBodyLabels K k → ℝ)
        (t : CubicArchGroup K → CubicBodyLabels K k → P),
      (∀ g l, |u g l| ≤ 1) →
      (∀ g ∈ β.body (cubicBodyCutoff K Z ρ), ∀ f ∈ A g, WindowSupport W H Z g f.val ∧
        ∃ hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0,
          quarticShellSlice a Z (archPairOf (cubicNormalizedPair f.val hd))) →
      (∫⁻ g in β.body (cubicBodyCutoff K Z ρ), ∑ f ∈ (A g).filter
          (fun f => Z^b < ((ternaryCubicDeltaStarData.badIdeal (c.point f)).val.absNorm:ℝ)),
          cubicBodyError a k Ω (u g) (t g) q S Y f ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M*Z^(5/6-b/192))*cubicArchHaarMeasure K β.F := by
  obtain ⟨M,Z₀,hM,hZ₀,hcnt⟩ := c.largeBad_count β W hW H b ρ hH hb hb' hρ hρ'
  obtain ⟨C,hC,hcost⟩ := c.weight_bound a k Ω hInv hs hS (b/192) (by positivity)
  refine ⟨C*M,Z₀,by positivity,hZ₀,?_⟩
  intro Z hZ Y A u t hu hA
  have hz : 0 < Z := by linarith
  let μ := cubicArchHaarMeasure K
  let F := β.body (cubicBodyCutoff K Z ρ)
  let U (g : CubicArchGroup K) := (A g).filter
    (fun f => Z^b < ((ternaryCubicDeltaStarData.badIdeal (c.point f)).val.absNorm:ℝ))
  have hcard : (∫⁻ g in F, ((U g).card:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (M*Z^(5/6-b/96))*μ β.F := by
    have hpt (g) (hg : g ∈ F) : ((U g).card:ℝ≥0∞) ≤ ENNReal.ofReal (M*Z^(5/6-b/96)) := by
      have h := hcnt Z hZ g hg (U g) (fun f hf => by
        obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hf
        obtain ⟨hw,hd,_⟩ := hA g hg f hm
        exact ⟨hw,hd,hl⟩)
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal h
    refine (setLIntegral_mono' (β.body_measurable _) hpt).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul' le_rfl (measure_mono (Set.inter_subset_left))
  have hh := weightedTail_lintegral_bound μ F U (fun g => cubicBodyError a k Ω (u g) (t g) q S Y)
    Z M C (b/96) (b/192) hz hM.le hC.le (μ β.F) hcard (fun g hg f hf => by
      obtain ⟨_,hd,hp⟩ := hA g hg f (Finset.mem_filter.mp hf).1
      exact hcost Z hz f hd hp (u g) (t g) (hu g) Y) (β.body_measurable _)
  rw [show (5/6:ℝ)-b/96+b/192=5/6-b/192 by ring] at hh
  exact hh

abbrev NonsingularIntegralCubic (K : Type) [Field K] [NumberField K] :=
  {x : Fin 10 → 𝓞 K // ternaryCubicDeltaStarData.eval x≠0}

def cubicClearedPair (x : NonsingularIntegralCubic K) : Pair K :=
  ternaryCubicExplicitInvariantPair.pairOfVector x.val x.property

def cubicSmallBadTailCondition (x : NonsingularIntegralCubic K) (Z a b B c₁ c₂ T : ℝ) : Prop :=
  ((ternaryCubicDeltaStarData.badIdeal x.val).val.absNorm:ℝ)≤Z^b ∧
  Z^a<((ternaryCubicDeltaStarData.squareDiscIdeal x.val).absNorm:ℝ) ∧
  orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval x.val)))≤B*Z ∧
  ∀ v : InfinitePlace K, c₁*T≤archLocalHeight (cubicClearedPair x) v ∧
    archLocalHeight (cubicClearedPair x) v≤c₂*T

theorem cubic_smallBadTailPair_mem (hC : LocalConductorInput K) {Z a b B c₁ c₂ T : ℝ}
    (hZ : 1≤Z) (hb : b≤a/2) (x : NonsingularIntegralCubic K)
    (hx : cubicSmallBadTailCondition x Z a b B c₁ c₂ T) :
    (cubicClearedPair x) ∈
      {p | ((actualConductorData hC).candidateNorm (pairClass p):ℝ)<B*Z^(1-a/4) ∧
        (∃ I : NonzeroIntegralIdeal K,(I.val.absNorm:ℝ)≤Z^(b/12) ∧ contentIdeal p=(I.val:NFFractionalIdeal K)) ∧
        ∀ v : InfinitePlace K, c₁*T≤archLocalHeight p v ∧ archLocalHeight p v≤c₂*T} := by
  let I := ternaryCubicExplicitInvariantPair
  let c := I.integralContentOfVector x.val x.property
  have hc : c≠0 := idealOfOrders_nonzero _ ((contentOrder_cofinite
    (I.pairOfVector x.val x.property)).mono fun v h=>by simp [h])
  have h6 (v : FinitePrime K) (hv : v∉ternaryCubicDeltaStarData.exceptionalPlaces K) :
      (6:𝓞 K)∉v.asIdeal := fun h=>hv (ternaryCubicDiscriminantData.scale_exceptional_wild (-157464)
        (by decide) (by decide) v h)
  have hcut := I.smallBad_conductor_cutoff hC x.val x.property h6 Z a b B hZ hb
    hx.2.2.1 hx.1 hx.2.1
  refine ⟨hcut,⟨⟨c,hc⟩,?_ ,(I.integralContentOfVector_coe x.val x.property).symm⟩,
    hx.2.2.2⟩
  have h := I.smallBad_contentNorm x.val x.property (Z^b) hx.1
  change (c.absNorm:ℝ)^12≤Z^b at h
  have hpow := Real.rpow_le_rpow (by positivity) h (show 0≤(1/12:ℝ) by norm_num)
  rw [←Real.rpow_natCast_mul (by positivity : 0≤(c.absNorm:ℝ)),←Real.rpow_mul (by linarith : 0≤Z)] at hpow
  norm_num at hpow
  simpa [div_eq_mul_inv] using hpow


include hInv hs hS in
theorem CubicRecordClearing.smallBad_support (hC : LocalConductorInput K) :
    ∃ B c₁ c₂ : ℝ, 0 < B ∧ 0 < c₁ ∧ ∀ Z ≥ 1, ∀ (δ b : ℝ), b ≤ δ/2 →
      ∀ (f : CubicBodyPoint q) (hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0),
      quarticShellSlice a Z (archPairOf (cubicNormalizedPair f.val hd)) →
      ∀ (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P), (∀ l, |u l| ≤ 1) →
      cubicBodyError a k Ω u t q S (Z^δ) f ≠ 0 →
      ((ternaryCubicDeltaStarData.badIdeal (c.point f)).val.absNorm:ℝ) ≤ Z^b →
      let x : NonsingularIntegralCubic K := ⟨c.point f,c.ne f hd⟩
      let T := Z^(1/(Module.finrank ℚ K:ℝ))
      cubicSmallBadTailCondition x Z δ b B c₁ c₂ T ∧
        ∃ p : BoundedInvariantPair hC (B*Z^(1-δ/4)) (Z^(b/12)) c₁ c₂ T, p.val = cubicClearedPair x := by
  obtain ⟨B,c₁,c₂,hB,hc,hbounds⟩ := c.bounds a
  refine ⟨B,c₁,c₂,hB,hc,?_⟩
  intro Z hZ δ b hb f hd hp u t hu he hsmall x T
  have hh : cubicSmallBadTailCondition x Z δ b B c₁ c₂ T :=
    ⟨hsmall,c.weight_support a k Ω hInv hs hS u t hu _ f hd he,hbounds Z (zero_lt_one.trans_le hZ) f hd hp⟩
  exact ⟨hh,⟨⟨_,cubic_smallBadTailPair_mem hC hZ hb x hh⟩,rfl⟩⟩


open MulAction Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped MatrixGroups

theorem cubicSection_stabilizer_bound :
    ∃ M : ℕ, ∀ {F : Type} [Field F] [CharZero F] (A B : F),
      Nat.card (stabilizer (PGL(Fin 3,F))ᵐᵒᵖ
        (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B))) ≤ M := by
  obtain ⟨M,hM⟩ := NormalizedFiber.cubic_stabilizer_list
  refine ⟨M,?_⟩
  intro F _ _ A B
  let f := TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B)
  have hJ : ((cubicTangentMatrix (cubicWeierstrassCoordinates A B)).submatrix
      cubicWeierstrassProjection id).det ≠ 0 :=
    cubicSLChart_weierstrass_minor (by norm_num) (by norm_num) A B
  obtain ⟨L,hcard,hL⟩ := hM f _ 1 (by simp) (TernaryCubic.transform_one f) _ hJ
  let S := stabilizer (PGL(Fin 3,F))ᵐᵒᵖ f
  have h (g : S) : ∃ t : L, ∃ G : GL (Fin 3) F, G.val = t.val ∧ op (ProjGenLinGroup.mk G) = g.val := by
    obtain ⟨H,hH⟩ := ProjGenLinGroup.mk_surjective g.val.unop
    have he : op (ProjGenLinGroup.mk H) = g.val := unop_injective hH
    have hf : H.val.det ≠ 0 := H.det_ne_zero
    have hfix : f.transform H.val = f := by rw [←cubicProjective_smul_mk,he]; exact g.property
    obtain ⟨t,ht,z,hz,hzt⟩ := hL H.val hf hfix
    let u : Fˣ := Units.mk0 z hz
    let G := (GeneralLinearGroup.scalar (Fin 3) u)⁻¹ * H
    have hs : (GeneralLinearGroup.scalar (Fin 3) u).val = z • (1 : Matrix (Fin 3) (Fin 3) F) := by
      ext i j
      simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,u]
    have hh : GeneralLinearGroup.scalar (Fin 3) u * G = H := by dsimp [G]; group
    refine ⟨⟨t,ht⟩,G,?_,?_⟩
    ·
      have hm := congrArg Units.val hh
      rw [Units.val_mul,hs,smul_mul_assoc,Matrix.one_mul,hzt] at hm
      exact (smul_right_injective (M := Matrix (Fin 3) (Fin 3) F) hz) hm
    · rw [←he]
      apply congrArg op
      refine ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u,?_⟩
      refine Eq.trans ?_ hh
      apply Units.ext
      simp only [Units.val_mul,hs,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,Matrix.mul_one]
  choose t G hG he using h
  refine (Nat.card_le_card_of_injective t ?_).trans (by simpa using hcard)
  intro g g' hgg
  apply Subtype.ext
  rw [←he,←he,show G g = G g' from Units.ext (by rw [hG,hG,hgg])]


include hInv in
theorem cubicTail_stabilizer_bound :
    ∃ M : ℕ, ∀ (f : TernaryCubic K), ternaryCubicDiscriminant f.coordinates ≠ 0 →
      ∀ (r : ArchSpace K) (u : CubicArchGroup K), u • r = archEmbed f →
        Finite (stabilizer (CubicArchGroup K) r) ∧ Nat.card (stabilizer (CubicArchGroup K) r) ≤ M := by
  obtain ⟨N,hN⟩ := cubicSection_stabilizer_bound
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  refine ⟨N^Fintype.card (InfinitePlace K),?_⟩
  intro f hd r u hu
  let p := cubicNormalizedPair f hd
  let A (v : InfinitePlace K) := algebraMap K v.Completion p.val.1
  let B (v : InfinitePlace K) := algebraMap K v.Completion p.val.2
  let r' : ArchSpace K := fun v => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))
  obtain ⟨z,hz⟩ := cubicArchSection_normalized v₀ (hInv v₀) f hd
  let G := CubicArchGroup K
  change z • r' = archEmbed f at hz
  have hr : orbitRel G (ArchSpace K) r r' := ⟨u⁻¹*z,by
    change (u⁻¹*z) • r' = r
    rw [mul_smul,hz,←hu,inv_smul_smul]⟩
  let e := (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv
  let T (v : InfinitePlace K) := stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ (r' v)
  have ht (v : InfinitePlace K) : Finite (T v) ∧ Nat.card (T v) ≤ N := by
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
    exact ⟨cubicSection_stabilizer_finite (A v) (B v),hN _ _⟩
  let : ∀ v, Finite (T v) := fun v => (ht v).1
  let φ : stabilizer G r' → ∀ v, T v := fun g v => ⟨g.val v,congrFun g.property v⟩
  have hi : Function.Injective φ :=
    fun _ _ h => Subtype.ext (funext fun v => congrArg Subtype.val (congrFun h v))
  let : Finite (stabilizer G r') := Finite.of_injective φ hi
  refine ⟨Finite.of_equiv _ e.symm,?_⟩
  rw [Nat.card_congr e]
  refine (Nat.card_le_card_of_injective φ hi).trans ?_
  rw [Nat.card_pi]
  simpa only [Finset.prod_const,Finset.card_univ] using
    (Finset.prod_le_prod (s:=Finset.univ) (fun v _ => (ht v).2))

include hInv in
theorem cubicTailPair_eq {x y : TernaryCubic K} (hx : ternaryCubicDiscriminant x.coordinates ≠ 0)
    (hy : ternaryCubicDiscriminant y.coordinates ≠ 0) (g : (PGL(Fin 3,K))ᵐᵒᵖ) (hg : g • y = x) :
    cubicNormalizedPair x hx = cubicNormalizedPair y hy := by
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [←show op (ProjGenLinGroup.mk G) = g from unop_injective hG,cubicProjective_smul_mk] at hg
  have h := ternaryCubicTransform_invariants v₀ (hInv v₀) y G.val G.det_ne_zero
  rw [hg] at h
  apply Subtype.ext
  simp only [cubicNormalizedPair,h.1,h.2]


def cubicTailModels (F : Set (CubicArchGroup K)) (T : CubicArchGroup K → Finset (CubicBodyPoint q)) :=
  {x : CubicBodyPoint q // ∃ g ∈ F, x ∈ T g}

def cubicTailRelation (F : Set (CubicArchGroup K)) (T : CubicArchGroup K → Finset (CubicBodyPoint q)) :
    Setoid (cubicTailModels F T) :=
  Setoid.comap (fun x => x.val.val)
    (orbitRel (cubicAdjointIntegralGroup K) (TernaryCubic K))

abbrev CubicTailOrbits (F : Set (CubicArchGroup K)) (T : CubicArchGroup K → Finset (CubicBodyPoint q)) :=
  Quotient (cubicTailRelation F T)

theorem cubicTailModels_finite (β : BetaDomain (cubicAdelicNormalizedBeta q))
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H Z ρ : ℝ) (hH : 0 < H) (hZ : 1 ≤ Z)
    (T : CubicArchGroup K → Finset (CubicBodyPoint q))
    (hw : ∀ g ∈ β.body (cubicBodyCutoff K Z ρ), ∀ x ∈ T g, WindowSupport W H Z g x.val) :
    Finite (cubicTailModels (β.body (cubicBodyCutoff K Z ρ)) T) := by
  obtain ⟨R,hR,hbox⟩ := cubicBetaBody_box q β W hW H hH
  have hR' := zero_lt_one.trans_le hR
  have hZ' := zero_lt_one.trans_le hZ
  change {x : CubicBodyPoint q | ∃ g ∈ β.body (cubicBodyCutoff K Z ρ), x ∈ T g}.Finite
  apply (cubicBodyPointBox_finite q (R * Z^(cubicBoxExponent K ρ)) (by positivity)).subset
  rintro x ⟨g,hg,hx⟩
  exact hbox Z ρ hZ g hg _ (hw g hg x hx)

include hInv in
theorem cubicTail_orbit_average (β : BetaDomain (cubicAdelicNormalizedBeta q)) :
    ∃ J : ℕ, ∀ (F W : Set (CubicArchGroup K)), F ⊆ β.F → MeasurableSet F → MeasurableSet W →
      ∀ (r : Pair K → ArchSpace K) (T : CubicArchGroup K → Finset (CubicBodyPoint q)),
      Finite (cubicTailModels F T) →
      (∀ g ∈ F, ∀ x ∈ T g, ∃ hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0,
        ∃ w ∈ W, archEmbed x.val = g • (w • r (cubicNormalizedPair x.val hd))) →
      (∫⁻ g in F, ((T g).card:ℝ≥0∞) ∂cubicArchHaarMeasure K) ≤
        (Nat.card (CubicTailOrbits F T):ℝ≥0∞)*J*cubicArchHaarMeasure K W⁻¹ := by
  obtain ⟨D,hD⟩ := cubicBetaGroup_finite_cosets (cubicAdelicNormalizedBeta q)
  obtain ⟨M,hM⟩ := cubicTail_stabilizer_bound hInv
  refine ⟨D.card*M,?_⟩
  intro F W hF hm hW r T hfin hw
  let μ := cubicArchHaarMeasure K
  let Γ := cubicBetaArchGroup (cubicAdelicNormalizedBeta q)
  let : Countable Γ := cubicBetaArchGroup_countable _
  let O := CubicTailOrbits F T
  let : Fintype O := Fintype.ofFinite _
  let X := cubicTailModels F T
  have hx (x : X) : ∃ hd : ternaryCubicDiscriminant x.val.val.coordinates ≠ 0,
      ∃ u : CubicArchGroup K, u • r (cubicNormalizedPair x.val.val hd) = archEmbed x.val.val := by
    obtain ⟨g,hg,hx⟩ := x.property
    obtain ⟨hd,w,_,he⟩ := hw g hg x.val hx
    exact ⟨hd,g*w,by rw [mul_smul,←he]⟩
  choose hd u hu using hx
  let R (o : O × D) := r (cubicNormalizedPair o.1.out.val.val (hd o.1.out))
  let U (o : O × D) := cubicRationalArchMap o.2.val * u o.1.out
  have hstab (o : O × D) := hM _ (hd o.1.out) (R o) _ (hu o.1.out)
  let w (g : CubicArchGroup K) := F.indicator (fun g => ((T g).card:ℝ≥0∞)) g
  have hle : (∫⁻ g in β.F, w g ∂μ) ≤
      0*μ β.F+(Fintype.card (O × D):ℝ≥0∞)*M*μ W⁻¹ := by
    apply pointOrbit_integral_le Γ μ β.domain R U W hW (fun o => (hstab o).1) _ _
      (fun o => by exact_mod_cast (hstab o).2)
    intro g _
    rw [zero_add]
    by_cases hg : g ∈ F
    · rw [show w g = ((T g).card:ℝ≥0∞) from Set.indicator_of_mem hg _]
      let y (x : ↥(T g)) : X := ⟨x.val,g,hg,x.property⟩
      let i (x : ↥(T g)) : O := Quotient.mk _ (y x)
      have hi (x : ↥(T g)) : ∃ γ ∈ cubicAdjointIntegralGroup K, γ • (i x).out.val.val = x.val.val := by
        obtain ⟨γ,hγ⟩ := Quotient.exact (s:=cubicTailRelation F T) (Quotient.out_eq (i x)).symm
        exact ⟨γ.val,γ.property,hγ⟩
      choose γ hγ he using hi
      choose d hd' hdγ using fun x => hD (γ x) (hγ x)
      let I (x : ↥(T g)) : O × D := ⟨i x,⟨d x,hd' x⟩⟩
      apply card_le_orbitWindowCount_sum Γ (T g) R U (fun x => archEmbed x.val.val)
        (fun _ _ h => Subtype.ext (Subtype.ext (cubicArchEmbed_injective h))) I
      · intro x
        refine ⟨⟨_,γ x*(d x)⁻¹,hdγ x,rfl⟩,?_⟩
        change cubicRationalArchMap (γ x*(d x)⁻¹) •
          ((cubicRationalArchMap (d x)*u (i x).out) • R (I x)) = archEmbed x.val.val
        have hr : u (i x).out • R (I x) = archEmbed (i x).out.val.val := hu _
        rw [mul_smul,hr,←mul_smul,←map_mul,inv_mul_cancel_right,←cubicRationalArchMap_smul,he]
      · intro x
        obtain ⟨hn,b,hb,hx⟩ := hw g hg x.val x.property
        refine ⟨b,hb,?_⟩
        rw [cubicTailPair_eq hInv hn (hd (i x).out) _ (he x)] at hx
        exact hx
    · rw [show w g = 0 from Set.indicator_of_notMem hg _]
      exact zero_le
  have heq : (∫⁻ g in F, ((T g).card:ℝ≥0∞) ∂μ) ≤ ∫⁻ g in β.F, w g ∂μ := by
    refine le_trans ?_ (lintegral_mono_set hF)
    apply setLIntegral_mono' hm
    intro g hg
    exact (Set.indicator_of_mem hg (fun g => ((T g).card:ℝ≥0∞))).symm.le
  refine heq.trans (hle.trans_eq ?_)
  rw [zero_mul,zero_add,Fintype.card_prod,Fintype.card_coe,Nat.card_eq_fintype_card (α:=O),Nat.cast_mul,Nat.cast_mul]
  ring


def cubicIntegralModel (x : Fin 10 → 𝓞 K) : TernaryCubic K :=
  TernaryCubic.ofCoordinates (fun i => (x i:K))

theorem CubicRecordClearing.model (x : CubicBodyPoint q) :
    cubicIntegralModel (c.point x) = x.val.scale (c.d:K) := by
  apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
  rw [cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates]
  exact funext fun i => (c.coeff x i).trans (TernaryCubic.scale_coordinates _ _ _).symm

theorem CubicRecordClearing.orbit_iff (x y : CubicBodyPoint q) :
    cubicIntegralModel (c.point x) ∈ MulAction.orbit (cubicAdjointIntegralGroup K) (cubicIntegralModel (c.point y)) ↔
      x.val ∈ MulAction.orbit (cubicAdjointIntegralGroup K) y.val := by
  rw [c.model,c.model]
  have hh (g : cubicAdjointIntegralGroup K) :
      g • (y.val.scale (c.d:K)) = (g • y.val).scale (c.d:K) := by
    change g.val • _ = (g.val • y.val).scale (c.d:K)
    obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.val.unop
    rw [←show op (ProjGenLinGroup.mk G) = g.val from unop_injective hG,
      cubicProjective_smul_mk,cubicProjective_smul_mk,TernaryCubic.scale_transform]
  constructor
  · rintro ⟨g,hg⟩
    have h := congrArg (fun f : TernaryCubic K => f.scale (c.d:K)⁻¹) ((hh g).symm.trans hg)
    refine ⟨g,?_⟩
    simpa only [TernaryCubic.scale_scale,inv_mul_cancel₀ c.hd,TernaryCubic.scale_one] using h
  · rintro ⟨g,hg⟩
    exact ⟨g,(hh g).trans (congrArg (fun f : TernaryCubic K => f.scale (c.d:K)) hg)⟩


/-- This finite collection is independent of the archimedean window,
the test, and the normalized adelic class. Only the exceptional set,
a single invariant pair, the bad-ideal cutoff and the box vary. -/
abbrev CubicIntegralFiber (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ) :=
  {x : NonsingularIntegralCubic K // cubicClearedPair x = p ∧
    ((ternaryCubicDeltaStarData.badIdeal x.val).val.absNorm:ℝ) ≤ L ∧
    (∀ v ∈ E, ternaryCubicDeltaStarData.singular (fun i => residueMap v (x.val i))) ∧
    ∀ i, x.val i ∈ integralArchBox R}

def cubicIntegralFiberRel (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ) :
    Setoid (CubicIntegralFiber E p L R) :=
  Setoid.comap (fun x => cubicIntegralModel x.val.val)
    (orbitRel (cubicAdjointIntegralGroup K) (TernaryCubic K))

abbrev CubicIntegralFiberOrbits (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ) :=
  Quotient (cubicIntegralFiberRel E p L R)

theorem cubicIntegralFiber_finite (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ)
    (hR : 0 ≤ R) : Finite (CubicIntegralFiber E p L R) := by
  let U := {x : Fin 10 → 𝓞 K | ∀ i, x i ∈ integralArchBox R}
  have hU : U.Finite := by
    apply (Set.Finite.pi' (fun _ : Fin 10 => integralArchBox_finite (K:=K) R hR)).subset
    exact fun _ h => h
  let : Finite U := hU
  let φ : CubicIntegralFiber E p L R → U := fun x => ⟨x.val.val,x.property.2.2.2⟩
  exact Finite.of_injective φ
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : U => x.val) h)))

theorem cubicIntegralFiberOrbits_finite (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ)
    (hR : 0 ≤ R) : Finite (CubicIntegralFiberOrbits E p L R) := by
  let := cubicIntegralFiber_finite E p L R hR
  infer_instance

theorem CubicRecordClearing.orbit_count
    (E : Finset (FinitePrime K))
    (hE : ∀ f v, v ∈ E → ternaryCubicDeltaStarData.singular (fun i => residueMap v (c.point f i)))
    (F : Set (CubicArchGroup K)) (T : CubicArchGroup K → Finset (CubicBodyPoint q))
    (p : Finset (Pair K)) (L R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ g ∈ F, ∀ x ∈ T g, ∃ hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0,
      cubicClearedPair ⟨c.point x,c.ne x hd⟩ ∈ p ∧
      ((ternaryCubicDeltaStarData.badIdeal (c.point x)).val.absNorm:ℝ) ≤ L ∧
      ∀ i, c.point x i ∈ integralArchBox R) :
    Nat.card (CubicTailOrbits F T) ≤ ∑ y ∈ p, Nat.card (CubicIntegralFiberOrbits E y L R) := by
  let O := CubicTailOrbits F T
  let X (o : O) := o.out.val
  have h (o : O) : ∃ hd : ternaryCubicDiscriminant (X o).val.coordinates ≠ 0,
      cubicClearedPair ⟨c.point (X o),c.ne (X o) hd⟩ ∈ p ∧
      ((ternaryCubicDeltaStarData.badIdeal (c.point (X o))).val.absNorm:ℝ) ≤ L ∧
      ∀ i, c.point (X o) i ∈ integralArchBox R := by
    obtain ⟨g,hg,hx⟩ := o.out.property
    exact hA g hg _ hx
  choose hd hp hb hr using h
  let x (o : O) : NonsingularIntegralCubic K := ⟨c.point (X o),c.ne (X o) (hd o)⟩
  let y (o : O) : ↥p := ⟨cubicClearedPair (x o), hp o⟩
  let t (o : O) : CubicIntegralFiber E (y o).val L R := ⟨x o,rfl,hb o,hE (X o),hr o⟩
  let V := Σ z : ↥p, CubicIntegralFiberOrbits E z.val L R
  let i : O → V := fun o => ⟨y o,Quotient.mk _ (t o)⟩
  let (z : ↥p) : Fintype (CubicIntegralFiberOrbits E z.val L R) :=
    @Fintype.ofFinite _ (cubicIntegralFiberOrbits_finite _ _ _ _ hR)
  have hi : Function.Injective i := by
    intro o o' he
    let forget (z : V) : Quotient (orbitRel (cubicAdjointIntegralGroup K) (TernaryCubic K)) :=
      Quotient.map (fun x => cubicIntegralModel x.val.val) (fun _ _ h => h) z.2
    have hq := congrArg forget he
    change Quotient.mk _ (cubicIntegralModel (c.point (X o))) =
      Quotient.mk _ (cubicIntegralModel (c.point (X o'))) at hq
    have hh := (c.orbit_iff (X o) (X o')).mp (Quotient.exact hq)
    rw [←Quotient.out_eq o,←Quotient.out_eq o']
    exact Quotient.sound hh
  have hle := Nat.card_le_card_of_injective i hi
  unfold V at hle
  rw [Nat.card_eq_fintype_card (α:=Σ z : ↥p, CubicIntegralFiberOrbits E z.val L R),
    Fintype.card_sigma] at hle
  simp only [← Nat.card_eq_fintype_card] at hle
  rw [← Finset.sum_attach p (fun y => Nat.card (CubicIntegralFiberOrbits E y L R)),←Finset.univ_eq_attach]
  exact hle


/-- Uniform finite list of the possible cleared pairs. The norm
condition is retained for the fixed-invariant field count. -/
theorem cubicTailPairs_count
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (δ b B c₁ c₂ : ℝ) (hδ : δ < 1/4) (hb : 0 ≤ b) (hba : b ≤ δ/2) (hB : 0 < B) (hc : 0 < c₁) :
    ∃ M Z₀ : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, ∀ T > 0, ∃ p : Finset (Pair K),
      (p.card:ℝ) ≤ M*Z^((1-δ/4)*(5/6)+b/6) ∧
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) ∧
      ∀ x : NonsingularIntegralCubic K, cubicSmallBadTailCondition x Z δ b B c₁ c₂ T →
        cubicClearedPair x ∈ p := by
  obtain ⟨M,hM,hpairs⟩ := boundedInvariantPair_count hC negative h c₁ c₂ hc
  obtain ⟨d,hd,hden⟩ := actualUnweightedDenominator hBW hA hC hst hP negative h
  have hpos := centralCountConstant_positive hC hst
  have hden' := (denominator_equiv hpos hd hden).isBigO
  obtain ⟨C,hC',hcount⟩ := hden'.exists_nonneg
  have ht : Tendsto (fun Z : ℝ => B*Z^(1-δ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ/4)).const_mul_atTop hB
  obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.mp (ht.eventually hcount.bound)
  refine ⟨M*C*centralCountConstant hC*B^(5/6:ℝ),max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro Z hZ T hT
  have hz : 1 ≤ Z := by linarith [le_max_left (2:ℝ) Z₀]
  have hz' := zero_lt_one.trans_le hz
  let X := BoundedInvariantPair hC (B*Z^(1-δ/4)) (Z^(b/12)) c₁ c₂ T
  obtain ⟨hfin,hnum⟩ := hpairs (B*Z^(1-δ/4)) (Z^(b/12)) T (Real.one_le_rpow hz (by positivity)) hT
  let : Fintype X := Fintype.ofFinite _
  let P := Finset.univ.image (fun x : X => x.val)
  let p := P.filter (fun y => orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z)
  refine ⟨p,?_,fun _ hy => (Finset.mem_filter.mp hy).2,?_⟩
  · have hp : p.card ≤ Nat.card X := by
      rw [Nat.card_eq_fintype_card,←Finset.card_univ]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le
    have hden₀ := hZ₀ Z ((le_max_right _ _).trans hZ)
    change ‖((sample ((actualConductorData hC).family negative) h (B*Z^(1-δ/4))).card:ℝ)‖ ≤
      C*‖centralCountConstant hC*(B*Z^(1-δ/4))^(5/6:ℝ)‖ at hden₀
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hden₀
    refine (show (p.card:ℝ) ≤ Nat.card X by exact_mod_cast hp).trans (hnum.trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden₀ hM) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hB.le (by positivity),←Real.rpow_mul hz'.le,
      ←Real.rpow_mul_natCast hz'.le,Real.rpow_add hz',show b/12*((2:ℕ):ℝ)=b/6 by push_cast; ring]
    ring
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨⟨_,cubic_smallBadTailPair_mem hC hz hba x hx⟩,
      Finset.mem_univ _,rfl⟩,?_⟩
    unfold cubicClearedPair
    rw [ternaryCubicExplicitInvariantPair.pairOfVector_discriminant]
    exact hx.2.2.1


theorem cubicBodyError_window
    (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P)
    (Y : ℝ) (f : CubicBodyPoint q) (he : cubicBodyError a k Ω u t q S Y f ≠ 0) :
    ∃ l d, Ω ((t l,cubicMixedCoeffs f.val),d) := by
  by_contra h
  have hn (l : CubicBodyLabels K k) : ¬∃ d, Ω ((t l,cubicMixedCoeffs f.val),d) := fun hd => h ⟨l,hd⟩
  apply he
  simp [cubicBodyError,cubicBodyFull,cubicBodyTruncated,truncatedWeight,recordDifference,
    signedRecordWeight,cubicBodyAux,hn]

include hInv hs hS in
/-- H ar192(ii). Separate the actual integrated error into a
power-saving term and explicit finite sets of integral orbits in
prescribed fibers. No upper bound for these orbit sets is assumed. -/
theorem cubicBodyTail_lintegral_bound
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (β : BetaDomain (cubicAdelicNormalizedBeta q)) (W : Set (CubicArchGroup K)) (hW : IsCompact W)
    (H δ b ρ : ℝ) (hH : 0 < H) (hδ : δ < 1/4) (hb : 0 < b) (hb' : b < 1/36)
    (hba : b ≤ δ/2) (hρ : 0 < ρ) (hρ' : 20*ρ < b/96) (E : Finset (FinitePrime K)) :
    ∃ M M' C B Z₀ : ℝ, ∃ J : ℕ, 0 < M ∧ 0 ≤ M' ∧ 0 < C ∧ 0 < B ∧ 2 ≤ Z₀ ∧
      ∀ Z ≥ Z₀, ∃ p : Finset (Pair K),
      (p.card:ℝ) ≤ M'*Z^((1-δ/4)*(5/6)+b/6) ∧
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) ∧
      ∀ (r : Pair K → ArchSpace K) (A : CubicArchGroup K → Finset (CubicBodyPoint q))
        (u : CubicArchGroup K → CubicBodyLabels K k → ℝ)
        (t : CubicArchGroup K → CubicBodyLabels K k → P),
      (∀ g l, |u g l| ≤ 1) →
      (∀ g ∈ β.body (cubicBodyCutoff K Z ρ), ∀ x ∈ A g, ∀ l d, Ω ((t g l,cubicMixedCoeffs x.val),d) →
        ∃ hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0,
          let y := cubicNormalizedPair x.val hd
          quarticShellSlice a Z (archPairOf y) ∧
          (∀ v i, ‖(r y v).coordinates i‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ)))) ∧
          ∃ w ∈ W, archEmbed x.val = g • (w • r y)) →
      let μ := cubicArchHaarMeasure K
      let R := Z^(cubicBoxExponent K (2*ρ))
      (∫⁻ g in β.body (cubicBodyCutoff K Z ρ), ∑ f ∈ A g,
          cubicBodyError a k Ω (u g) (t g) q S (Z^δ) f ∂μ) ≤
        ENNReal.ofReal (C*Z^(b/192)) *
          (ENNReal.ofReal (M*Z^(5/6-b/96))*μ β.F +
          ((∑ y ∈ p, Nat.card (CubicIntegralFiberOrbits E y (Z^b) R)):ℕ)*J*μ W⁻¹) := by
  obtain ⟨c,hE⟩ := cubicRecordClearing_exists q S E
  obtain ⟨M,Z₁,hM,hZ₁,hlarge⟩ := c.largeBad_count β W hW H b ρ hH hb hb' hρ hρ'
  obtain ⟨C,hC',hcost⟩ := c.weight_bound a k Ω hInv hs hS (b/192) (by positivity)
  obtain ⟨B,c₁,c₂,hB,hc,hbounds⟩ := c.bounds a
  obtain ⟨M',Z₂,hM',_,hpairs⟩ := cubicTailPairs_count hBW hA hC hst hP negative h
    δ b B c₁ c₂ hδ hb.le hba hB hc
  obtain ⟨R₀,_,hbox⟩ := cubicBetaBody_box q β W hW H hH
  obtain ⟨Z₃,hclear⟩ := c.large_box R₀ (2*ρ) (by positivity)
  obtain ⟨J,havg⟩ := cubicTail_orbit_average hInv β
  refine ⟨M,M',C,B,max Z₁ (max Z₂ Z₃),J,hM,hM',hC',hB,hZ₁.trans (le_max_left _ _),?_⟩
  intro Z hZ
  obtain ⟨hz₁,hz₂,hz₃⟩ := (show Z₁ ≤ Z ∧ Z₂ ≤ Z ∧ Z₃ ≤ Z by simpa only [max_le_iff] using hZ)
  have hz : 0 < Z := by linarith
  have hz' : 1 ≤ Z := by linarith
  let L := Z^(1/(Module.finrank ℚ K:ℝ))
  obtain ⟨p,hp,hp',hmem⟩ := hpairs Z hz₂ L (by unfold L; positivity)
  refine ⟨p,hp,hp',?_⟩
  intro r A u t hu hw μ R
  let F := β.body (cubicBodyCutoff K Z ρ)
  let e (g : CubicArchGroup K) (f : CubicBodyPoint q) := cubicBodyError a k Ω (u g) (t g) q S (Z^δ) f
  let T (g : CubicArchGroup K) := (A g).filter fun f => e g f ≠ 0
  let P (f : CubicBodyPoint q) := Z^b < ((ternaryCubicDeltaStarData.badIdeal (c.point f)).val.absNorm:ℝ)
  let U (g : CubicArchGroup K) := (T g).filter P
  let V (g : CubicArchGroup K) := (T g).filter fun f => ¬P f
  have hwin (g) (hg : g ∈ F) (f) (hf : f ∈ T g) :
      WindowSupport W H Z g f.val ∧
      ∃ hd : ternaryCubicDiscriminant f.val.coordinates ≠ 0,
        quarticShellSlice a Z (archPairOf (cubicNormalizedPair f.val hd)) ∧
        ∃ w ∈ W, archEmbed f.val = g • (w • r (cubicNormalizedPair f.val hd)) := by
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hf
    obtain ⟨l,d,hld⟩ := cubicBodyError_window a k Ω _ _ _ _ he
    obtain ⟨hd,hp,hr,w,hW',he'⟩ := hw g hg f ha l d hld
    exact ⟨⟨w,hW',_,hr,he'⟩,hd,hp,w,hW',he'⟩
  let N := ∑ y ∈ p, Nat.card (CubicIntegralFiberOrbits E y (Z^b) R)
  have hn : Nat.card (CubicTailOrbits F V) ≤ N := by
    apply c.orbit_count E hE _ V p (Z^b) R (by unfold R; positivity)
    intro g hg x hx
    obtain ⟨hx',hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hw',hd,hp',_⟩ := hwin g hg x hx'
    have hsq := c.weight_support a k Ω hInv hs hS _ _ (hu g) _ _ hd (Finset.mem_filter.mp hx').2
    have hsmall := le_of_not_gt hl
    refine ⟨hd,hmem _ ⟨hsmall,hsq,hbounds Z hz x hd hp'⟩,hsmall,hclear Z hz₃ hz _ ?_⟩
    rw [show 2*ρ/2=ρ by ring]
    exact hbox Z ρ hz' g hg _ hw'
  have hsmall : (∫⁻ g in F, ((V g).card:ℝ≥0∞) ∂μ) ≤ (N:ℝ≥0∞)*J*μ W⁻¹ := by
    refine le_trans (havg F W Set.inter_subset_left (β.body_measurable _) hW.measurableSet r V
      (cubicTailModels_finite β W hW H Z ρ hH hz' V
        (fun g hg f hf => (hwin g hg f (Finset.mem_filter.mp hf).1).1)) ?_) ?_
    · intro g hg x hx
      obtain ⟨_,hd,_,hh⟩ := hwin g hg x (Finset.mem_filter.mp hx).1
      exact ⟨hd,hh⟩
    · exact mul_le_mul' (mul_le_mul' (by exact_mod_cast hn) le_rfl) le_rfl
  let C' := ENNReal.ofReal (C*Z^(b/192))
  let M₀ := ENNReal.ofReal (M*Z^(5/6-b/96))
  have hpt (g) (hg : g ∈ F) : (∑ f ∈ A g, e g f) ≤ C'*(M₀+((V g).card:ℝ≥0∞)) := by
    have hcard : ((U g).card:ℝ≥0∞) ≤ M₀ := by
      have h := hlarge Z hz₁ g hg (U g) (fun f hf => by
        obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hf
        obtain ⟨hw',hd,_⟩ := hwin g hg f hm
        exact ⟨hw',hd,hl⟩)
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal h
    have he : (U g).card+(V g).card=(T g).card :=
      Finset.card_filter_add_card_filter_not (s:=T g) (p:=P)
    calc
      _ = ∑ f ∈ T g, e g f := (Finset.sum_filter_of_ne (fun _ _ hn => hn)).symm
      _ ≤ ∑ _ ∈ T g, C' := Finset.sum_le_sum fun f hf => by
        obtain ⟨_,hd,hp',_⟩ := hwin g hg f hf
        exact hcost Z hz f hd hp' (u g) (t g) (hu g) _
      _ = C'*((T g).card:ℝ≥0∞) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        rw [←he,Nat.cast_add]
        exact mul_le_mul' le_rfl (add_le_add_left hcard _)
  refine (setLIntegral_mono' (β.body_measurable _) hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
    lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)) hsmall)


section LocalReduction

variable {E : Finset (FinitePrime K)} {y : Pair K} {L R : ℝ}

def cubicDiscSupport (p : Pair K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (coeffOrder_cofinite (shortCurve p).Δ)).toFinset

theorem mem_cubicDiscSupport (p : Pair K) (v : FinitePrime K) :
    v ∈ cubicDiscSupport p ↔ coeffOrder v (shortCurve p).Δ ≠ 0 := Set.Finite.mem_toFinset _

variable (x : CubicIntegralFiber E y L R)

def cubicFiberBadSet (x : CubicIntegralFiber E y L R) :=
  idealPrimeSupport (ternaryCubicDeltaStarData.badIdeal x.val.val)

theorem cubicFiberDisc (x : CubicIntegralFiber E y L R) :
    (shortCurve y).Δ = algebraMap (𝓞 K) K (ternaryCubicDeltaStarData.eval x.val.val) := by
  refine (congrArg (fun p : Pair K => (shortCurve p).Δ) x.property.1.symm).trans ?_
  exact ternaryCubicExplicitInvariantPair.pairOfVector_discriminant _ _

include x in
theorem cubicDiscSupport_norm :
    primeSetNorm (cubicDiscSupport y) ≤ orderProduct (fun v => coeffOrder v (shortCurve y).Δ) := by
  rw [orderProduct_eq_prod _ (cubicDiscSupport y)
    (fun v hv => not_not.mp (fun h => hv ((mem_cubicDiscSupport y v).mpr h)))]
  unfold primeSetNorm
  apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
  intro v hv
  have hne := (mem_cubicDiscSupport y v).mp hv
  have hν : 0 ≤ coeffOrder v (shortCurve y).Δ := by
    rw [cubicFiberDisc x]
    exact globalInteger_coeffOrder_nonneg v _
  simpa only [zpow_one] using
    (zpow_le_zpow_right₀ (primeNorm_one_le v) (show (1:ℤ) ≤ coeffOrder v (shortCurve y).Δ by omega))

theorem cubicFiberBadSet_subset : cubicFiberBadSet x ⊆ cubicDiscSupport y := by
  intro v hv
  have h := (mem_idealPrimeSupport _ _).mp hv
  rw [ternaryCubicDeltaStarData.badIdeal_multiplicity] at h
  apply (mem_cubicDiscSupport y v).mpr
  rw [cubicFiberDisc x]
  intro hz
  have hle := ternaryCubicDeltaStarData.badOrder_le x.val.val v
  rw [hz,Int.toNat_zero] at hle
  omega

theorem cubicFiberSmooth (v : FinitePrime K)
    (hv : v ∈ cubicDiscSupport y) (ht : v ∉ cubicFiberBadSet x) :
    v ∉ E ∧ ternaryCubicDeltaStarData.eval (fun i => residueMap v (x.val.val i)) = 0 ∧
    ¬ ternaryCubicDeltaStarData.singular (fun i => residueMap v (x.val.val i)) := by
  let D := ternaryCubicDeltaStarData
  have hz : D.badOrder x.val.val v = 0 := by
    have h := not_not.mp (fun hn => ht ((mem_idealPrimeSupport _ _).mpr hn))
    rwa [D.badIdeal_multiplicity] at h
  have hn := (mem_cubicDiscSupport y v).mp hv
  rw [cubicFiberDisc x] at hn
  have hν := globalInteger_coeffOrder_nonneg v (D.eval x.val.val)
  change coeffOrder v (algebraMap (𝓞 K) K (D.eval x.val.val)) ≠ 0 at hn
  have hp : 0 < (coeffOrder v (algebraMap (𝓞 K) K (D.eval x.val.val))).toNat := by omega
  have hbad : ¬D.singular (fun i => residueMap v (x.val.val i)) := by
    intro hh
    change (if _ then _ else 0) = 0 at hz
    rw [ite_eq_left (Or.inr hh)] at hz
    omega
  refine ⟨fun h => hbad (x.property.2.2.1 v h), ?_, hbad⟩
  have hd : residueMap v (D.eval x.val.val) = 0 := by
    apply (residueMap_eq_zero v _).mpr
    have he := (globalInteger_mem_primePower_iff v (D.eval x.val.val) x.val.property 1).mpr (by omega)
    simpa using he
  change residueMap v (MvPolynomial.eval x.val.val (D.poly (𝓞 K))) = 0 at hd
  rw [D.eval_map] at hd
  exact hd

theorem cubicFiberLocalOrder (v : FinitePrime K) :
    let f := globalCubicLocalModel x.val.val v
    f.discriminant v≠0 ∧
      localNatOrder v (ternaryCubicDiscriminant
        (f.localIntegralCoeffs v (globalCubicLocalModel_integral x.val.val v))) ≤
      (coeffOrder v (shortCurve y).Δ).toNat := by
  let a := fun i => algebraMap (𝓞 K) (LocalIntegers v) (x.val.val i)
  let f := globalCubicLocalModel x.val.val v
  have he := ternaryCubicDeltaStarData.local_eval_ne_zero x.val.val x.val.property v
  change ternaryCubicDeltaStarData.eval a≠0 at he
  rw [ternaryCubicDeltaStar_eval] at he
  have h := (mul_ne_zero_iff.mp he).2
  refine ⟨?_,?_⟩
  · rw [← f.localIntegralDiscriminant_map v (globalCubicLocalModel_integral x.val.val v),
      globalCubicLocalModel_integralCoeffs]
    exact fun hz=>h (Subtype.ext hz)
  · rw [globalCubicLocalModel_integralCoeffs,cubicFiberDisc x,
      ← ternaryCubicDeltaStarData.diagonalVector_order _ x.val.property v]
    change localNatOrder v (ternaryCubicDiscriminant a)≤localNatOrder v (ternaryCubicDeltaStarData.eval a)
    rw [ternaryCubicDeltaStar_eval,localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp he).1 h]
    omega

theorem cubicFiberAdelic (x : Fin 10 → 𝓞 K) (v : FinitePrime K) :
    cubicAdelicModel (cubicIntegralModel x) v = globalCubicLocalModel x v := by
  rw [cubicAdelicModel,cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates]
  rfl


def cubicFiberMatrix (g : (PGL(Fin 3,K))ᵐᵒᵖ) (v : FinitePrime K) :=
  cubicProjectiveRepresentative v (rationalCubicLocalMap v g).unop

theorem cubicFiberMatrix_transform (z : CubicIntegralFiber E y L R) (g : (PGL(Fin 3,K))ᵐᵒᵖ)
    (hg : g • cubicIntegralModel x.val.val = cubicIntegralModel z.val.val) (v : FinitePrime K) :
    (globalCubicLocalModel x.val.val v).transform (cubicFiberMatrix g v).val =
      globalCubicLocalModel z.val.val v := by
  have he : op (ProjGenLinGroup.mk (cubicFiberMatrix g v)) = rationalCubicLocalMap v g :=
    unop_injective (cubicProjectiveRepresentative_spec v _)
  rw [←cubicProjective_smul_mk,he,←cubicFiberAdelic,←cubicFiberAdelic,←hg,cubicAdelicModel_smul]
  rfl

def cubicFiberCode (g : (PGL(Fin 3,K))ᵐᵒᵖ) (v : FinitePrime K) :=
  Quotient.mk (localProjectiveMatrixSetoid v 3) (cubicFiberMatrix g v).val

theorem cubicFiberCode_injective (z z' : CubicIntegralFiber E y L R) (g g' : (PGL(Fin 3,K))ᵐᵒᵖ)
    (hg : g • cubicIntegralModel x.val.val = cubicIntegralModel z.val.val)
    (hg' : g' • cubicIntegralModel x.val.val = cubicIntegralModel z'.val.val)
    (hc : ∀ v : FinitePrime K, cubicFiberCode g v = cubicFiberCode g' v) :
    (cubicIntegralFiberRel E y L R) z z' := by
  have hh : g * g'⁻¹ ∈ cubicAdjointIntegralGroup K := by
    change ∀ v : FinitePrime K, rationalCubicLocalMap v (g*g'⁻¹) ∈ localCubicU v
    intro v
    rw [map_mul,map_inv]
    have hm := (localCubicU_rightRel v (cubicFiberMatrix g' v) (cubicFiberMatrix g v)).mpr
      (Quotient.exact (hc v).symm)
    rw [cubicFiberMatrix,cubicFiberMatrix,cubicProjectiveRepresentative_spec,
      cubicProjectiveRepresentative_spec,op_unop,op_unop] at hm
    exact QuotientGroup.rightRel_apply.mp hm
  change cubicIntegralModel z.val.val ∈ MulAction.orbit (cubicAdjointIntegralGroup K)
    (cubicIntegralModel z'.val.val)
  refine ⟨⟨_,hh⟩,?_⟩
  change (g*g'⁻¹) • cubicIntegralModel z'.val.val = _
  rw [←hg',mul_smul,inv_smul_smul,hg]

def cubicFiberSmallPrimes (K : Type) [Field K] [NumberField K] (N : ℕ) :=
  (smallPrimes_finite K N).toFinset

include hInv in
theorem cubicFiberSmooth_bound :
    ∃ M N : ℕ, ∀ {p : Pair K} {L R : ℝ}
      (z : CubicIntegralFiber (cubicFiberSmallPrimes K N) p L R)
      (v : FinitePrime K), v ∈ cubicDiscSupport p \ cubicFiberBadSet z →
      Finite (smoothAdmissibleCubicCosets v (globalCubicLocalModel z.val.val v)) ∧
      Nat.card (smoothAdmissibleCubicCosets v (globalCubicLocalModel z.val.val v)) ≤ M := by
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨M,N,hM⟩ := smoothAdmissibleCubicCosets_uniform v₀ hInv
  refine ⟨M,N,?_⟩
  intro p L R z v hv
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hv
  have he := (cubicFiberSmooth z v hs ht).1
  have hn : ¬ ((6:𝓞 K) ∈ v.asIdeal ∨ v.asIdeal.absNorm ≤ N) := by
    intro ha
    exact he ((Set.Finite.mem_toFinset _).mpr ha)
  have h6 := (not_or.mp hn).1
  have h₂ := tameResidue_two_ne_zero v h6
  have h₃ := tameResidue_three_ne_zero v h6
  have h₆ : (6:LocalResidue v) ≠ 0 := by
    rw [show (6:LocalResidue v) = 2*3 by norm_num]
    exact mul_ne_zero h₂ h₃
  refine hM v h₂ h₃ ?_ ?_ ?_ _ (globalCubicLocalModel_integral _ _) (cubicFiberLocalOrder z v).1
  · rw [show (1296:LocalResidue v) = 6^4 by norm_num]
    exact pow_ne_zero _ h₆
  · rw [show (46656:LocalResidue v) = 6^6 by norm_num]
    exact pow_ne_zero _ h₆
  · rw [localResidueField_card]
    exact lt_of_not_ge (not_or.mp hn).2

include hInv in
theorem cubicFiber_count_same_record (M : ℕ)
    (hM : ∀ v ∈ cubicDiscSupport y \ cubicFiberBadSet x,
      Finite (smoothAdmissibleCubicCosets v (globalCubicLocalModel x.val.val v)) ∧
      Nat.card (smoothAdmissibleCubicCosets v (globalCubicLocalModel x.val.val v)) ≤ M)
    {Y : Type} (z : Y → CubicIntegralFiber E y L R)
    (hbad : ∀ i, cubicFiberBadSet (z i) = cubicFiberBadSet x)
    (hinj : ∀ i j, (cubicIntegralFiberRel E y L R) (z i) (z j) → i = j)
    (hg : ∀ i, ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ, g • cubicIntegralModel x.val.val = cubicIntegralModel (z i).val.val) :
    (Nat.card Y:ℝ) ≤ L^36*((M:ℝ)+1)^(cubicDiscSupport y).card := by
  let f := globalCubicLocalModel x.val.val
  let B := cubicFiberBadSet x
  let T := cubicDiscSupport y \ B
  let U (v : FinitePrime K) := ↥(admissibleCubicCosets v (f v))
  let V (v : FinitePrime K) := ↥(smoothAdmissibleCubicCosets v (f v))
  choose g hg using hg
  have hU (i) (v : FinitePrime K) : cubicFiberCode (g i) v ∈ admissibleCubicCosets v (f v) := by
    refine ⟨(cubicFiberMatrix (g i) v).val,(cubicFiberMatrix (g i) v).det_ne_zero,?_,rfl⟩
    unfold f
    rw [cubicFiberMatrix_transform x (z i) _ (hg i)]
    exact globalCubicLocalModel_integral _ _
  have hV (i) (v : T) : cubicFiberCode (g i) v.val ∈ smoothAdmissibleCubicCosets v.val (f v.val) := by
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp v.property
    have hz := cubicFiberSmooth (z i) v.val hs (by rw [hbad]; exact ht)
    exact ⟨(cubicFiberMatrix (g i) v.val).val,diagonalVector (z i).val.val v.val,
      (cubicFiberMatrix (g i) v.val).det_ne_zero,cubicFiberMatrix_transform x (z i) _ (hg i) v.val,
      hz.2.1,hz.2.2,rfl⟩
  let W := (∀ v : B, U v.val) × (∀ v : T, V v.val)
  let φ : Y → W := fun i =>
    ⟨fun v => ⟨_,hU i v.val⟩,fun v => ⟨_,hV i v⟩⟩
  have hφ : Function.Injective φ := by
    intro i j h
    apply hinj i j
    apply cubicFiberCode_injective x (z i) (z j) (g i) (g j) (hg i) (hg j)
    intro v
    by_cases hv : v ∈ B
    · exact congrArg (fun p : W => (p.1 ⟨v,hv⟩).val) h
    by_cases hs : v ∈ cubicDiscSupport y
    · exact congrArg (fun p : W => (p.2 ⟨v,Finset.mem_sdiff.mpr ⟨hs,hv⟩⟩).val) h
    obtain ⟨hd,hν⟩ := cubicFiberLocalOrder x v
    have hzero := not_not.mp (fun hn => hs ((mem_cubicDiscSupport y v).mpr hn))
    rw [hzero,Int.toNat_zero] at hν
    have hu := admissibleCubicCosets_good_card v (hInv v) (f v)
      (globalCubicLocalModel_integral _ _) hd (Nat.eq_zero_of_le_zero hν)
    let : Subsingleton (U v) := (Nat.card_eq_one_iff_unique.mp hu).1
    exact congrArg (fun t : U v => t.val) (Subsingleton.elim ⟨_,hU i v⟩ ⟨_,hU j v⟩)
  obtain ⟨hfin,hcard⟩ := cubicBadCosetProduct_bound hInv x.val.val x.val.property
  let : Finite (∀ v : B, U v.val) := hfin
  let (v : T) : Finite (V v.val) := (hM v.val v.property).1
  have hW : (Nat.card Y : ℝ) ≤ (Nat.card W : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective φ hφ
  refine hW.trans ?_
  unfold W
  rw [Nat.card_prod,Nat.cast_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact hcard.trans (pow_le_pow_left₀ (by positivity) x.property.2.1 36)
  · rw [Nat.card_pi,Nat.cast_prod]
    calc
      _ ≤ ∏ _ : T, ((M:ℝ)+1) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun v _ =>
        le_trans (Nat.cast_le.mpr (hM v.val v.property).2) (le_add_of_nonneg_right zero_le_one))
      _ = ((M:ℝ)+1)^T.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by simp) (Finset.card_le_card Finset.sdiff_subset)


def cubicRationalFiberRel (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ) :
    Setoid (CubicIntegralFiber E p L R) :=
  Setoid.comap (fun x => cubicIntegralModel x.val.val)
    (orbitRel ((PGL(Fin 3,K))ᵐᵒᵖ) (TernaryCubic K))

abbrev CubicRationalFiberOrbits (E : Finset (FinitePrime K)) (p : Pair K) (L R : ℝ) :=
  Quotient (cubicRationalFiberRel E p L R)

def cubicFiberTag (u : CubicIntegralFiberOrbits E y L R) :
    CubicRationalFiberOrbits E y L R × ↥(cubicDiscSupport y).powerset :=
  ⟨Quotient.mk _ u.out,⟨cubicFiberBadSet u.out,Finset.mem_powerset.mpr (cubicFiberBadSet_subset u.out)⟩⟩

include hInv in
theorem cubicFiber_count_tag (M : ℕ)
    (hM : ∀ z : CubicIntegralFiber E y L R, ∀ v ∈ cubicDiscSupport y \ cubicFiberBadSet z,
      Finite (smoothAdmissibleCubicCosets v (globalCubicLocalModel z.val.val v)) ∧
      Nat.card (smoothAdmissibleCubicCosets v (globalCubicLocalModel z.val.val v)) ≤ M)
    (t : CubicRationalFiberOrbits E y L R × ↥(cubicDiscSupport y).powerset) :
    (Nat.card {u : CubicIntegralFiberOrbits E y L R // cubicFiberTag u = t}:ℝ) ≤
      L^36*((M:ℝ)+1)^(cubicDiscSupport y).card := by
  let Y := {u : CubicIntegralFiberOrbits E y L R // cubicFiberTag u = t}
  cases isEmpty_or_nonempty Y with
  | inl h =>
    change (Nat.card Y:ℝ) ≤ _
    simp only [Nat.card_of_isEmpty,Nat.cast_zero]
    positivity
  | inr h =>
    obtain ⟨i₀⟩ := h
    let z (i : Y) := i.val.out
    have eq (i : Y) : cubicFiberTag i.val = cubicFiberTag i₀.val := i.property.trans i₀.property.symm
    apply cubicFiber_count_same_record hInv (z i₀) M (hM _) z
    · intro i
      exact congrArg (fun p => p.2.val) (eq i)
    · intro i j he
      apply Subtype.ext
      exact (Quotient.out_eq _).symm.trans ((Quotient.sound he).trans (Quotient.out_eq _))
    · intro i
      have hh : (cubicRationalFiberRel E y L R) (z i) (z i₀) :=
        Quotient.exact (congrArg Prod.fst (eq i))
      exact hh

include hInv in
/-- At a fixed cleared pair, only the number of rational projective
orbits remains. All primes required by the smooth estimate are forced
into the bad set by the common denominator. -/
theorem cubicFiber_count_rational (ε : ℝ) (hε : 0 < ε) :
    ∃ E : Finset (FinitePrime K), ∃ C : ℝ, 0 < C ∧
      ∀ (p : Pair K) (L R Z : ℝ), 0 ≤ R → 0 ≤ Z →
        orderProduct (fun v => coeffOrder v (shortCurve p).Δ) ≤ Z →
        (Nat.card (CubicIntegralFiberOrbits E p L R):ℝ) ≤
          C * L^36 * Z^ε * (Nat.card (CubicRationalFiberOrbits E p L R):ℝ) := by
  obtain ⟨M,N,hM⟩ := cubicFiberSmooth_bound hInv
  obtain ⟨C,hC,hconst⟩ := const_pow_primeSet_small_exponent (K:=K) (2*(M+1)) ε hε
  let E := cubicFiberSmallPrimes K N
  refine ⟨E,C,hC,?_⟩
  intro p L R Z hR hZ hD
  let X := CubicIntegralFiber E p L R
  let I := CubicIntegralFiberOrbits E p L R
  let Q := CubicRationalFiberOrbits E p L R
  let S := cubicDiscSupport p
  let T := Q × ↥S.powerset
  let φ : I → T := cubicFiberTag
  let : Finite X := cubicIntegralFiber_finite E p L R hR
  let : Fintype T := Fintype.ofFinite _
  cases isEmpty_or_nonempty I with
  | inl h =>
    change (Nat.card I:ℝ) ≤ _
    simp only [Nat.card_of_isEmpty,Nat.cast_zero]
    positivity
  | inr h =>
    obtain ⟨i⟩ := h
    have hS := (hconst S).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (primeSetNorm_pos S).le ((cubicDiscSupport_norm i.out).trans hD) hε.le) hC.le)
    push_cast at hS
    calc
      _ = ∑ t : T, (Nat.card {i : I // φ i = t}:ℝ) := by
        rw [←Nat.card_congr (Equiv.sigmaFiberEquiv φ),Nat.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _ : T, L^36*((M:ℝ)+1)^S.card := Finset.sum_le_sum (fun t _ =>
        cubicFiber_count_tag hInv M hM t)
      _ = (Nat.card T:ℝ)*(L^36*((M:ℝ)+1)^S.card) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      _ = (2*((M:ℝ)+1))^S.card*L^36*(Nat.card Q:ℝ) := by
        rw [show Nat.card T = Nat.card Q * 2^S.card by
          unfold T
          rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥S.powerset),
            Fintype.card_coe,Finset.card_powerset]]
        push_cast
        rw [mul_pow]
        ring
      _ ≤ C*Z^ε*L^36*(Nat.card Q:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity)) (by positivity)
      _ = _ := by change _ = C*L^36*Z^ε*(Nat.card Q:ℝ); ring

end LocalReduction

theorem cubicTail_saving (M M' C C' B Z b δ : ℝ) (J N U : ℕ) (V W : ℝ≥0∞)
    (hM : 0 < M) (hM' : 0 ≤ M') (hC : 0 < C) (hC' : 0 < C') (hB : 0 < B) (hZ : 1 ≤ Z)
    (hb : 0 < b) (hsmall : (36+1/6)*b ≤ (5/6)*δ/8)
    (hV : V ≠ ⊤) (hW : W ≠ ⊤)
    (hN : (N:ℝ) ≤ M'*Z^((1-δ/4)*(5/6)+b/6)*(C'*(Z^b)^36*(B*Z)^(δ/48)*U)) :
    ENNReal.ofReal (C*Z^(b/192)) *
      (ENNReal.ofReal (M*Z^(5/6-b/96))*V + (N:ℝ≥0∞)*J*W) ≤
    ENNReal.ofReal ((C*M*V.toReal + C*M'*C'*B^(δ/48)*J*W.toReal) *
      Z^(5/6-b/192) * (1 + (U:ℝ)*Z^(-(δ/16)))) := by
  have hz : 0 < Z := by linarith
  have hreal :
      ENNReal.ofReal (C*Z^(b/192)) *
        (ENNReal.ofReal (M*Z^(5/6-b/96))*V + (N:ℝ≥0∞)*J*W) =
      ENNReal.ofReal (C*Z^(b/192) * (M*Z^(5/6-b/96)*V.toReal + (N:ℝ)*J*W.toReal)) := by
    rw [ENNReal.ofReal_mul (p:=C*Z^(b/192)) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p:=M*Z^(5/6-b/96)) (by positivity), ENNReal.ofReal_toReal hV,
      ENNReal.ofReal_mul (p:=(N:ℝ)*J) (by positivity), ENNReal.ofReal_mul (p:=(N:ℝ)) (by positivity),
      ENNReal.ofReal_toReal hW,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  rw [hreal]
  apply ENNReal.ofReal_le_ofReal
  let A := C*M*V.toReal
  let D := C*M'*C'*B^(δ/48)*J*W.toReal
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ : C*Z^(b/192) * (M*Z^(5/6-b/96)*V.toReal) = A*Z^(5/6-b/192) := by
    rw [show 5/6-b/192 = b/192 + (5/6-b/96) by ring,Real.rpow_add hz]
    unfold A
    ring
  have h₂ : C*Z^(b/192) * ((N:ℝ)*J*W.toReal) ≤ D * Z^(5/6-b/192)*((U:ℝ)*Z^(-(δ/16))) := by
    let t := b/192 + ((1-δ/4)*(5/6)+b/6) + b*(36:ℕ) + δ/48
    calc
      _ ≤ C*Z^(b/192) *
          (M'*Z^((1-δ/4)*(5/6)+b/6)*(C'*(Z^b)^36*(B*Z)^(δ/48)*U)*J*W.toReal) := by gcongr
      _ = D * U * Z^t := by
        unfold t D
        rw [Real.mul_rpow hB.le hz.le,Real.rpow_add hz _ (δ/48),Real.rpow_add hz _ (b*(36:ℕ)),
          Real.rpow_add hz (b/192),Real.rpow_mul_natCast hz.le]
        ring
      _ ≤ D * U * Z^((5/6-b/192)+-(δ/16)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hZ
        unfold t
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_add hz]; ring
  rw [mul_add,h₁]
  refine (add_le_add (le_refl _) h₂).trans ?_
  change _ ≤ (A+D) * Z^(5/6-b/192) * (1 + (U:ℝ)*Z^(-(δ/16)))
  rw [mul_add,mul_one]
  gcongr <;> linarith

include hInv hs hS in
/-- Quantitative reduction of H ar192(ii). The finite maximum U is
over the actual rational orbits represented in the cleared box. -/
theorem cubicBodyTail_rational_bound
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (β : BetaDomain (cubicAdelicNormalizedBeta q)) (W : Set (CubicArchGroup K)) (hW : IsCompact W)
    (H δ b ρ : ℝ) (hH : 0 < H) (hδ : δ < 1/4) (hb : 0 < b) (hb' : b < 1/36)
    (hba : b ≤ δ/2) (hρ : 0 < ρ) (hρ' : 20*ρ < b/96)
    (hsmall : (36+1/6)*b ≤ (5/6)*δ/8) :
    ∃ E : Finset (FinitePrime K), ∃ M' C B Z₀ : ℝ, 0 ≤ M' ∧ 0 ≤ C ∧ 0 < B ∧ 2 ≤ Z₀ ∧
      ∀ Z ≥ Z₀, ∃ p : Finset (Pair K),
      (p.card:ℝ) ≤ M'*Z^((1-δ/4)*(5/6)+b/6) ∧
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) ∧
      ∀ (r : Pair K → ArchSpace K) (A : CubicArchGroup K → Finset (CubicBodyPoint q))
        (u : CubicArchGroup K → CubicBodyLabels K k → ℝ)
        (t : CubicArchGroup K → CubicBodyLabels K k → P),
      (∀ g l, |u g l| ≤ 1) →
      (∀ g ∈ β.body (cubicBodyCutoff K Z ρ), ∀ x ∈ A g, ∀ l d, Ω ((t g l,cubicMixedCoeffs x.val),d) →
        ∃ hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0,
          let y := cubicNormalizedPair x.val hd
          quarticShellSlice a Z (archPairOf y) ∧
          (∀ v i, ‖(r y v).coordinates i‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ)))) ∧
          ∃ w ∈ W, archEmbed x.val = g • (w • r y)) →
      let μ := cubicArchHaarMeasure K
      let R := Z^(cubicBoxExponent K (2*ρ))
      let U := p.sup fun y => Nat.card (CubicRationalFiberOrbits E y (Z^b) R)
      (∫⁻ g in β.body (cubicBodyCutoff K Z ρ), ∑ f ∈ A g,
          cubicBodyError a k Ω (u g) (t g) q S (Z^δ) f ∂μ) ≤
        ENNReal.ofReal (C * Z^(5/6-b/192) * (1 + (U:ℝ)*Z^(-(δ/16)))) := by
  obtain ⟨E,C',hC₀,hlocal⟩ := cubicFiber_count_rational hInv (δ/48) (by linarith)
  obtain ⟨M,M',C,B,Z₀,J,hM,hM',hC',hB,hZ₀,htail⟩ :=
    cubicBodyTail_lintegral_bound a k Ω hInv hs hS hBW hA hC hst hP negative h β W hW
      H δ b ρ hH hδ hb hb' hba hρ hρ' E
  let μ := cubicArchHaarMeasure K
  let D := C*M*(μ β.F).toReal + C*M'*C'*B^(δ/48)*J*(μ W⁻¹).toReal
  refine ⟨E,M',D,B,Z₀,hM',by unfold D; positivity,hB,hZ₀,?_⟩
  intro Z hZ
  obtain ⟨p,hp,hD,h⟩ := htail Z hZ
  refine ⟨p,hp,hD,?_⟩
  intro r A u t hu hw μ' R U
  have hz : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  have hw' : μ W⁻¹ ≠ ⊤ := hW.inv.measure_lt_top.ne
  refine (h r A u t hu hw).trans ?_
  apply cubicTail_saving M M' C C' B Z b δ J _ U (μ β.F) (μ W⁻¹)
    hM hM' hC' hC₀ hB hz hb hsmall β.finite hw'
  rw [Nat.cast_sum]
  let V := C'*(Z^b)^36*(B*Z)^(δ/48)
  have hV : 0 ≤ V := by unfold V; positivity
  calc
    _ ≤ ∑ _ ∈ p, V * U := by
      apply Finset.sum_le_sum
      intro y hy
      have hU : Nat.card (CubicRationalFiberOrbits E y (Z^b) R) ≤ U :=
        Finset.le_sup (f:=fun y => Nat.card (CubicRationalFiberOrbits E y (Z^b) R)) hy
      exact (hlocal y _ R _ (by unfold R; positivity) (by positivity) (hD y hy)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU) hV)
    _ = (p.card:ℝ)*(V*U) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end SelmerRank.CubicPoint
