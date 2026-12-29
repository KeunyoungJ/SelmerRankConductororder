import SelmerRank.QuarticBetaArchTail
import SelmerRank.QuarticNormalizedRecordWeight
import SelmerRank.QuarticSignedPointTail
import SelmerRank.QuarticBodyVector

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField MatrixGroups Topology ENNReal Pointwise nonZeroDivisors

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticTwistedPoint (q : QuarticAdelicClass K) := QuarticPoint.QuarticBodyPoint q

variable {q : QuarticAdelicClass K}

abbrev quarticRecordVector (f : QuarticTwistedPoint q) : AdelicVectors K 5 := QuarticPoint.quarticBodyVector q f

theorem quarticRecordVector_order (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) (v : FinitePrime K) :
    (localNatOrder v (quarticDeltaStarData.eval (quarticRecordVector f v)):ℤ) =
      coeffOrder v (314928*f.val.discInvariant) := by
  have h := localNatOrder_val v _ ((QuarticPoint.quarticBodyVector_record q f hf).1 v)
  have hne : 314928*f.val.discInvariant ≠ 0 := mul_ne_zero (by norm_num) hf
  rw [QuarticPoint.quarticBodyVector_delta,localValuation_algebraMap_exp v hne,residueThreshold,
    WithZero.exp_injective.eq_iff] at h
  unfold quarticRecordVector
  omega

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}

/-- A single clearing scalar for the full twisted lattice. Including the
finite places of S avoids losing selected order one at a marked place. -/
structure QuarticRecordClearing (q : QuarticAdelicClass K) (S : Finset (FinitePrime K)) where
  d : 𝓞 K
  hd : (d:K) ≠ 0
  hS : ∀ v ∈ S, 1 ≤ coeffOrder v (d:K)
  point : QuarticTwistedPoint q → Fin 5 → 𝓞 K
  clear : ∀ f, integralQuartic (point f) = f.val.scaleCoeffs (d:K)

theorem quarticRecordClearing_nonempty (q : QuarticAdelicClass K) (S : Finset (FinitePrime K)) :
    Nonempty (QuarticRecordClearing q S) := by
  obtain ⟨d,hd,h⟩ := quarticCoefficientIdeal_common_denominator q
  choose a ha ha' using fun v : FinitePrime K => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let t := ∏ v ∈ S, a v
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => ha' v)
  have htd : ((t*d:𝓞 K):K) ≠ 0 := fun h => (mul_ne_zero ht hd) (RingOfIntegers.coe_injective h)
  have hm (f : QuarticTwistedPoint q) := (quarticNormalizedVector_integral_iff q f.val.coeffs).mp
    ((quarticNormalizedBeta_integral_iff q f.val).mp f.property)
  choose x hx using fun (f : QuarticTwistedPoint q) (i : Fin 5) => h i _ (hm f i)
  refine ⟨t*d,htd,?_,fun f i => t*x f i,?_⟩
  · intro v hv
    have hvt : t*d ∈ v.asIdeal := by
      have hu : a v ∣ t := Finset.dvd_prod_of_mem a hv
      exact Ideal.mem_of_dvd _ (hu.trans (dvd_mul_right _ _)) (ha v)
    have hj := (v.valuation_lt_one_iff_mem (K:=K) (r:=t*d)).mpr hvt
    rw [valuation_eq_exp_coeffOrder v htd,←WithZero.exp_zero,WithZero.exp_lt_exp] at hj
    omega
  · intro f
    unfold integralQuartic
    rw [←BinaryQuartic.ofCoeffs_coeffs (f.val.scaleCoeffs _)]
    congr 1
    funext i
    rw [BinaryQuartic.scaleCoeffs_coeffs,map_mul]
    exact (congrArg ((t:K)*·) (hx f i)).trans (mul_assoc _ _ _).symm

theorem QuarticRecordClearing.injective (c : QuarticRecordClearing q S) :
    Function.Injective c.point := by
  intro f g h
  apply Subtype.ext
  have he := (c.clear f).symm.trans ((congrArg integralQuartic h).trans (c.clear g))
  have hu := congrArg (fun y : BinaryQuartic K => y.scaleCoeffs (c.d:K)⁻¹) he
  simpa only [BinaryQuartic.scaleCoeffs_mul,inv_mul_cancel₀ c.hd,BinaryQuartic.scaleCoeffs_one] using hu

theorem BinaryQuartic.scaleCoeffs_IJ {F : Type} [Field F] (f : BinaryQuartic F) (d : F) :
    (f.scaleCoeffs d).I = d^2*f.I ∧ (f.scaleCoeffs d).J = d^3*f.J := by
  constructor <;> simp only [scaleCoeffs,I,J] <;> ring

theorem QuarticRecordClearing.eval (c : QuarticRecordClearing q S) (f : QuarticTwistedPoint q) :
    algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f)) =
      (c.d:K)^6 * (314928*f.val.discInvariant) := by
  rw [quarticDeltaStar_eq,c.clear]
  unfold BinaryQuartic.discInvariant
  rw [(f.val.scaleCoeffs_IJ _).1,(f.val.scaleCoeffs_IJ _).2]
  ring

theorem QuarticRecordClearing.ne (c : QuarticRecordClearing q S) (f : QuarticTwistedPoint q)
    (hf : f.val.nonsingular) : quarticDeltaStarData.eval (c.point f) ≠ 0 := by
  intro h
  have he := c.eval f
  rw [h,map_zero] at he
  exact mul_ne_zero (pow_ne_zero 6 c.hd) (mul_ne_zero (by norm_num) hf) he.symm

theorem QuarticRecordClearing.order (c : QuarticRecordClearing q S) (f : QuarticTwistedPoint q)
    (hf : f.val.nonsingular) (v : FinitePrime K) :
    coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f))) =
      6*coeffOrder v (c.d:K) + localNatOrder v (quarticDeltaStarData.eval (quarticRecordVector f v)) := by
  have hne : 314928*f.val.discInvariant ≠ 0 := mul_ne_zero (by norm_num) hf
  rw [c.eval,coeffOrder_mul v (pow_ne_zero 6 c.hd) hne,coeffOrder_pow v c.hd,quarticRecordVector_order f hf]
  norm_num

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}

theorem QuarticRecordClearing.order_le (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) (v : FinitePrime K) :
    localNatOrder v (quarticDeltaStarData.eval (quarticRecordVector f v)) ≤
      (coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f)))).toNat := by
  rw [c.order f hf v]
  have h : 0 ≤ coeffOrder v (c.d:K) := globalInteger_coeffOrder_nonneg v c.d
  omega

theorem QuarticRecordClearing.active_subset (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) :
    quarticDeltaStarData.activePrimes S (quarticRecordVector f) ⊆
      quarticDeltaStarData.activePrimes S (diagonalVector (c.point f)) := by
  let D := quarticDeltaStarData
  intro v hv
  obtain ⟨he,hv⟩ := (D.activePrimes_mem S _ ((QuarticPoint.quarticBodyVector_record q f hf).2) v).mp hv
  apply (D.activePrimes_mem S _ (D.diagonalVector_deep_finite _ (c.ne f hf)) v).mpr
  refine ⟨(localResidueIdeal_iff v 2 _).mpr (Or.inr ?_),hv⟩
  rw [D.diagonalVector_order _ (c.ne f hf)]
  exact (((localResidueIdeal_iff v 2 _).mp he).resolve_left ((QuarticPoint.quarticBodyVector_record q f hf).1 v)).trans
    (c.order_le f hf v)

theorem QuarticRecordClearing.selected_le (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) :
    let D := quarticDeltaStarData
    let V := quarticRecordVector f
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
      · rw [c.order f hf v]
        have := c.hS v hv
        omega
      · have hv' := (D.activePrimes_mem S _ ((QuarticPoint.quarticBodyVector_record q f hf).2) v).mp hv
        exact (((localResidueIdeal_iff v 2 _).mp hv'.1).resolve_left
          ((QuarticPoint.quarticBodyVector_record q f hf).1 v)).trans (c.order_le f hf v)
    rw [ite_eq_left (Or.inr he)]
    exact_mod_cast c.order_le f hf v
  · positivity

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}

def quarticTwistedWeightError (a : IntegralContent K) (Y : ℝ)
    (Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ) (f : QuarticTwistedPoint q)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ≥0∞ :=
  let D := quarticDeltaStarData
  let S := primes.val
  let V := quarticRecordVector f
  ENNReal.ofReal |quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel f.val) *
    Ψ V (S ∪ D.activePrimes S V) - D.truncatedWeight S Y
      (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) V|

theorem quarticTwistedWeightError_eq (a : IntegralContent K) (Y : ℝ)
    (Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    quarticTwistedWeightError a Y Ψ f primes = quarticDeltaStarData.weightError S Y
      (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) (quarticRecordVector f) := by
  dsimp only [quarticTwistedWeightError,weightError]
  have he : quarticFullVectorWeight a (quarticRecordVector f) = _ := quarticFullVectorWeight_normalized a q f
  rw [←he,quarticFullVectorWeight_eq_active a _ ((QuarticPoint.quarticBodyVector_record q f hf).1)
    ((QuarticPoint.quarticBodyVector_record q f hf).2) primes,signedRecordWeight_full]

theorem QuarticRecordClearing.weight_support {a : IntegralContent K}
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a)
    (c : QuarticRecordClearing q primes.val)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular)
    (Y : ℝ) (Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ)
    (he : quarticTwistedWeightError a Y Ψ f primes ≠ 0) :
    Y < ((quarticDeltaStarData.squareDiscIdeal (c.point f)).absNorm:ℝ) := by
  rw [quarticTwistedWeightError_eq _ _ _ _ hf primes] at he
  exact lt_of_not_ge (fun h => he (quarticDeltaStarData.weightError_of_small _ _ _ _
    ((c.selected_le f hf).trans h)))

theorem QuarticRecordClearing.weight_bound {a : IntegralContent K}
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a)
    (c : QuarticRecordClearing q primes.val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : QuarticTwistedPoint q), f.val.nonsingular → ∀ Z Y : ℝ,
      orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f)))) ≤ Z →
      ∀ Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ, (∀ y J,|Ψ y J|≤1) →
        quarticTwistedWeightError a Y Ψ f primes ≤ ENNReal.ofReal (C*Z^ε) := by
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) ε hε
  refine ⟨C,hC,?_⟩
  intro f hf Z Y hZ Ψ hΨ
  let D := quarticDeltaStarData
  let S := primes.val
  rw [quarticTwistedWeightError_eq _ _ _ _ hf primes]
  apply (D.weightError_le_three_pow S Y _ (signedRecordWeight_abs S _ Ψ (quarticRecordPlaceWeight_abs a) hΨ) _).trans
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Finset.card_le_card (c.active_subset f hf))).trans ?_
  exact (h _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (primeSetNorm_pos _).le ((D.diagonalVector_active_norm S _ (c.ne f hf)).trans hZ) hε.le) hC.le)

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

local instance quarticRecordCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def QuarticTailWindow (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (f : BinaryQuartic K) : Prop :=
  ∃ (p : ArchPair K) (hp : quarticShellSlice a Z p) (σ b : ArchSectionLabels K),
    archActualWindow σ b p hp.1.1 (archQuarticScale K Z) (archQuarticScale_pos K hZ) g (quarticArchEmbedding f)

theorem quarticTailWindow_of_shell {P D : Type} {Ω : (P × ArchPair K) × D → Prop}
    {a : IntegralContent K} {Z : ℝ} {hZ : 0 < Z} {σ b : ArchSectionLabels K} {t : P}
    {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : quarticMixedCoeffs f ∈ quarticShellWindow Ω σ b a Z hZ g t) :
    QuarticTailWindow a Z hZ g f := by
  obtain ⟨p,hp,_,hh⟩ := h
  refine ⟨p,hp,σ,b,?_⟩
  rw [←archQuarticOfMixed_rational]
  exact hh

def QuarticTailSection (Z : ℝ) (hZ : 0 < Z) (r : QuarticArchSpace K) : Prop :=
  ∃ (p : ArchPair K) (hp : archRegular p),
    letI : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
    ∃ c : ArchSectionIndex (archSignVector (archPairCurve p)),
      r = uniformArchTuple (archPairCurve p) (archQuarticScale K Z) (archQuarticScale_pos K hZ) c

variable {a : IntegralContent K} {Z : ℝ} {hZ : 0 < Z}
  {g : QuarticArchGroup K} {f : BinaryQuartic K}

theorem QuarticTailWindow.section (h : QuarticTailWindow a Z hZ g f) :
    ∃ r : QuarticArchSpace K, QuarticTailSection Z hZ r ∧
      ∃ k ∈ quarticArchSmallWindow K, quarticArchEmbedding f = g • (k • r) := by
  obtain ⟨p,hp,σ,b,hw⟩ := h
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp.1.1 v).2.2)
  obtain ⟨i,_,_,k,hk,he⟩ := hw
  refine ⟨_,⟨p,hp.1.1,i,rfl⟩,k,hk,?_⟩
  change k • uniformArchTuple (archPairCurve p) (archQuarticScale K Z) (archQuarticScale_pos K hZ) i =
    g⁻¹ • quarticArchEmbedding f at he
  rw [he,smul_inv_smul]

theorem QuarticTailWindow.nonsingular (h : QuarticTailWindow a Z hZ g f) : f.nonsingular := by
  let v : InfinitePlace K := Classical.choice inferInstance
  obtain ⟨r,⟨p,hp,hp'⟩,k,_,he⟩ := h.section
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  obtain ⟨i,rfl⟩ := hp'
  rw [←mul_smul] at he
  apply (BinaryQuartic.map_nonsingular f (algebraMap K v.Completion)).mp
  change (quarticArchEmbedding f v).nonsingular
  rw [he]
  let G := quarticProjectiveRepresentative ((g*k) v).unop
  exact ((uniformArchTuple (archPairCurve p) _ (archQuarticScale_pos _ hZ) i v).normalized_transform G.val
    G.det_ne_zero).2.2.mpr (uniformArchTuple_nonsingular _ _ _ i v)

theorem QuarticTailWindow.slice (h : QuarticTailWindow a Z hZ g f) :
    quarticShellSlice a Z (archPairOf (quarticNormalizedPair f h.nonsingular)) := by
  obtain ⟨p,hp,σ,b,hw⟩ := h
  have hinv := archActualWindow_invariants hw
  have he : (mixedEmbedding K f.normalizedA,mixedEmbedding K f.normalizedB) = p := by
    apply Prod.ext
    · apply archCompletionOfMixed_ext
      intro v
      rw [archCompletionOfMixed_rational,←(hinv v).1]
      simp only [quarticArchEmbedding,BinaryQuartic.normalizedA,f.map_I,map_div₀,map_neg,map_ofNat]
    · apply archCompletionOfMixed_ext
      intro v
      rw [archCompletionOfMixed_rational,←(hinv v).2]
      simp only [quarticArchEmbedding,BinaryQuartic.normalizedB,f.map_J,map_div₀,map_neg,map_ofNat]
  exact he.symm ▸ hp

theorem QuarticTailSection.unique {r r' : QuarticArchSpace K}
    (h : QuarticTailSection Z hZ r) (h' : QuarticTailSection Z hZ r') (hg : g • r = r') : r = r' := by
  obtain ⟨p,hp,hi⟩ := h
  obtain ⟨p',hp',hj⟩ := h'
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  let : ∀ v, (archPairCurve p' v).IsElliptic := archPairCurve_elliptic p' (fun v => (hp' v).2.2)
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  let s := archQuarticScale K Z
  have hs : 0 < s := archQuarticScale_pos K hZ
  have he (v : InfinitePlace K) : archCompletionOfMixed v p.1 = archCompletionOfMixed v p'.1 ∧
      archCompletionOfMixed v p.2 = archCompletionOfMixed v p'.2 := by
    let G := quarticProjectiveRepresentative (g v).unop
    have hn := (r v).normalized_transform G.val G.det_ne_zero
    have hgj : (r v).transform G.val = r' v := congrFun hg v
    rw [hgj,hi,hj] at hn
    have hu := (uniformArchFiber v (archPairCurve p v) s hs (i v)).val.property
    have hv := (uniformArchFiber v (archPairCurve p' v) s hs (j v)).val.property
    exact ⟨hu.1.symm.trans (hn.1.symm.trans hv.1),hu.2.1.symm.trans (hn.2.1.symm.trans hv.2.1)⟩
  have hpq : p = p' := Prod.ext (archCompletionOfMixed_ext (fun v => (he v).1))
    (archCompletionOfMixed_ext (fun v => (he v).2))
  subst p'
  rw [hi,hj] at hg ⊢
  have hij : i = j := by
    funext v
    apply (uniformArchFiber_bijective v (archPairCurve p v) s hs).1
    exact Quotient.sound ⟨quarticProjectiveRepresentative (g v).unop,congrFun hg v⟩
  rw [hij]

end SelmerRank
end
