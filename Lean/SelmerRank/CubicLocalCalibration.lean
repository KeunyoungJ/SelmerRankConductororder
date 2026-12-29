import SelmerRank.CubicLocalCharts
import SelmerRank.CubicLocalAdmissible
import SelmerRank.CubicLocalChange
import SelmerRank.QuarticLocalHaarPushforward
import Mathlib.MeasureTheory.Group.ModularCharacter
import SelmerRank.CubicKummer
import SelmerRank.RepresentationEulerFactors
import SelmerRank.DiscriminantHeight
import SelmerRank.QuarticLocalJacobianFactor
import SelmerRank.QuarticPlaceUniformPrecision

/-! Normalization of the local projective Haar measure and the arithmetic
factor in the pushforward formula. The unscaled pair has Jacobian 36,
and the reciprocal stabilizer mass contributes the inverse norm of 3.
The resulting rational scalar is 12 at every place. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Matrix MulOpposite MulAction MeasureTheory Set NumberField Filter
open scoped Classical NumberField MatrixGroups ENNReal NNReal Topology

namespace SelmerRank.CubicLocalCalibration
open CubicLocalCharts
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "G" => LocalCubicPGL v
local notation "U" => localCubicU v

def groupVolume : ℝ := (1-(primeNorm v)⁻¹^2)*(1-(primeNorm v)⁻¹^3)

theorem groupVolume_eq : groupVolume v = representationGoodFactor (primeNorm v) 3 := by
  simp [groupVolume,representationGoodFactor,specialLinearFactor,Finset.prod_range_succ,one_div,inv_pow]

theorem groupVolume_pos : 0 < groupVolume v := by
  rw [groupVolume_eq]
  exact representationGoodFactor_pos (primeNorm_gt_one v) _

section Haar
variable [MeasurableSpace (LocalCubicPGL v)] [BorelSpace (LocalCubicPGL v)]

def integralCompact : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨(U : Set G),localCubicU_isCompact v⟩,by
    rw [(localCubicU_isOpen v).interior_eq]
    exact ⟨1,(U).one_mem⟩⟩

/-- Haar measure on the ambient projective group with the chart normalization. -/
def groupHaar : Measure G :=
  ENNReal.ofReal (groupVolume v) • Measure.haarMeasure (integralCompact v)

instance groupHaar_isHaar : (groupHaar v).IsHaarMeasure := by
  apply Measure.IsHaarMeasure.smul
  · exact (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
  · exact ENNReal.ofReal_ne_top

theorem groupHaar_U : groupHaar v (U : Set G) = ENNReal.ofReal (groupVolume v) := by
  have h : Measure.haarMeasure (integralCompact v) (U : Set G) = 1 :=
    Measure.haarMeasure_self (K₀:=integralCompact v)
  rw [groupHaar,Measure.smul_apply,h,smul_eq_mul,mul_one]

theorem groupHaar_coset (g : G) :
    groupHaar v ((fun x => g*x) ⁻¹' (U : Set G)) = ENNReal.ofReal (groupVolume v) := by
  rw [measure_preimage_mul,groupHaar_U]

omit [MeasurableSpace (LocalCubicPGL v)] [BorelSpace (LocalCubicPGL v)] in
theorem subgroup_preimage (g : U) (S : Set U) :
    Subtype.val '' ((fun x => g*x) ⁻¹' S) =
      (fun x => g.val*x) ⁻¹' (Subtype.val '' S) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨g⁻¹*y,by rw [mem_preimage,mul_inv_cancel_left]; exact hy,by
      change g.val⁻¹*y.val = x
      rw [he,inv_mul_cancel_left]⟩

theorem groupHaar_piece (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) :
    groupHaar v (Subtype.val '' piece v n c) = localFieldVectorHaar v 8 (B v n c.2) := by
  let μ : Measure U := (groupHaar v).comap Subtype.val
  have he (S : Set U) : μ S = groupHaar v (Subtype.val '' S) :=
    (MeasurableEmbedding.subtype_coe (localCubicU_isOpen v).measurableSet).comap_apply _ _
  let : μ.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff μ).mp
    intro g S _
    rw [he,he,subgroup_preimage,measure_preimage_mul]
  have hm : μ univ = ENNReal.ofReal (groupVolume v) := by
    rw [he,Set.image_univ,Subtype.range_val,groupHaar_U]
  rw [←he]
  exact piece_mass v μ hm n hn c

end Haar

def factor : ℝ := ‖(12:F)‖ * groupVolume v

theorem factor_pos : 0 < factor v := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact mul_pos (norm_pos_iff.mpr (by norm_num)) (groupVolume_pos v)

theorem factor_eq :
    ‖(36:F)‖ * groupVolume v * primeNorm v ^ localNatOrder v 3 = factor v := by
  have he : ‖(3:F)‖ = (primeNorm v)^(-(localNatOrder v 3:ℤ)) :=
    localField_norm_integral v 3 (localNatCast_ne_zero v (by decide : (3:ℕ)≠0))
  have hn : ‖(3:F)‖ * primeNorm v ^ localNatOrder v 3 = 1 := by
    rw [he,_root_.zpow_neg,zpow_natCast,inv_mul_cancel₀ (pow_ne_zero _ (primeNorm_pos v).ne')]
  rw [mul_right_comm,show (36:F) = 12*3 by ring,norm_mul,mul_assoc ‖(12:F)‖,hn,mul_one,factor]

local instance completionCharZero : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

/-- Jacobian times total chart volume times the reciprocal stabilizer sum
on the soluble fiber. No good-prime restriction is made. -/
theorem orbit_chart_factor (hI : FisherCubicDiscriminantInvariant v) (hM : MattuckInput K)
    (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal ‖(36:F)‖ *
      (∑' c : Cell v n, localFieldVectorHaar v 8 (B v n c.2)) *
      (∑' o : CubicKummer.SolubleOrbit E,
        (Nat.card (stabilizer (PGL(Fin 3,F))ᵐᵒᵖ o.out.val):ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (factor v) := by
  rw [cell_volume v n hn,CubicKummer.solubleOrbit_mass_finitePlace_ennreal v hI hM E,
    ←factor_eq v,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (groupVolume_pos v).le),
    ENNReal.ofReal_mul (norm_nonneg _)]
  rfl

theorem scalar_cofinite :
    ∀ᶠ w : FinitePrime K in cofinite, ‖(12:LocalField w)‖ = 1 := by
  filter_upwards [localNatOrder_natCast_cofinite (K:=K) 12 (by decide)] with w hw
  have he : ‖(12:LocalField w)‖ = (primeNorm w)^(-(localNatOrder w (12:LocalIntegers w):ℤ)) :=
    localField_norm_integral w 12 (localNatCast_ne_zero w (by decide : (12:ℕ)≠0))
  change localNatOrder w (12:LocalIntegers w) = 0 at hw
  rw [he,hw]
  norm_num

theorem factor_good :
    ∀ᶠ w : FinitePrime K in cofinite, factor w = representationGoodFactor (primeNorm w) 3 := by
  filter_upwards [scalar_cofinite (K:=K)] with w hw
  rw [factor,hw,one_mul,groupVolume_eq]

theorem factor_defect :
    Summable (fun w : FinitePrime K => factor w - 1) := by
  have h : Summable (fun w : FinitePrime K => 1-representationGoodFactor (primeNorm w) 3) := by
    apply Summable.of_nonneg_of_le
      (fun w => sub_nonneg.mpr (representationGoodFactor_le_one (primeNorm_gt_one w) 3))
      (fun w => representationGoodFactor_deficit (primeNorm_gt_one w) 3)
    simpa [Real.rpow_ofNat,div_eq_mul_inv] using
      ((primeNorm_series (K:=K) (s:=2) (by norm_num)).mul_left 8)
  apply h.neg.congr_cofinite
  filter_upwards [factor_good (K:=K)] with w hw
  rw [hw]
  ring

theorem factor_product :
    HasProd (factor : FinitePrime K → ℝ) (∏' w : FinitePrime K, factor w) ∧
      0 < ∏' w : FinitePrime K, factor w := by
  have hpos := factor_pos (K:=K)
  have h := Real.summable_log_one_add_of_summable (factor_defect (K:=K))
  have hlog : Summable (fun w : FinitePrime K => Real.log (factor w)) := by
    simpa only [add_sub_cancel] using h
  exact ⟨(Real.multipliable_of_summable_log hpos hlog).hasProd,
    (Real.rexp_tsum_eq_tprod hpos hlog) ▸ Real.exp_pos _⟩

variable (K)

theorem scalar_product :
    (12:ℝ)^(Module.finrank ℚ K) * (∏' w : FinitePrime K, ‖(12:LocalField w)‖) = 1 := by
  have hp := NumberField.prod_abs_eq_one (show (12:K)≠0 by norm_num)
  rw [←finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K:=K)).symm] at hp
  change (∏ w : InfinitePlace K,w (12:K)^w.mult) *
    (∏ᶠ w : FinitePrime K,NumberField.FinitePlace.mk w (12:K)) = 1 at hp
  have harch (w : InfinitePlace K) : w (12:K) = 12 := w.map_natCast (12:ℕ)
  have hfin (w : FinitePrime K) : ‖(12:LocalField w)‖ = NumberField.FinitePlace.mk w (12:K) := by
    simp only [NumberField.FinitePlace.mk_apply,map_ofNat]
  simp_rw [harch,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,←hfin] at hp
  have hs : (fun w : FinitePrime K => ‖(12:LocalField w)‖).HasFiniteMulSupport :=
    eventually_cofinite.mp scalar_cofinite
  rw [tprod_eq_finprod hs]
  exact hp

theorem factor_global :
    (12:ℝ)^(Module.finrank ℚ K) * (∏' w : FinitePrime K, factor w) =
      ∏' w : FinitePrime K, representationGoodFactor (primeNorm w) 3 := by
  have hs : (fun w : FinitePrime K => ‖(12:LocalField w)‖).HasFiniteMulSupport :=
    eventually_cofinite.mp scalar_cofinite
  have hf : Multipliable (fun w : FinitePrime K => ‖(12:LocalField w)‖) :=
    multipliable_of_hasFiniteMulSupport hs
  have hg := (representationGoodFactor_product (K:=K) 3).1.multipliable
  simp_rw [factor,groupVolume_eq]
  rw [hf.tprod_mul hg,←mul_assoc,scalar_product,one_mul]

section Unimodular
variable {L : Type} [Field L]

/-- A cyclic permutation turns an invertible diagonal matrix into a
matrix whose cube is scalar. -/
def cycle : GL (Fin 3) L :=
  GeneralLinearGroup.mk'' !![0,0,1; 1,0,0; 0,1,0] (by simp [Matrix.det_fin_three])

theorem diagonal_cycle_cube (g : GL (Fin 3) L) (d : Fin 3 → L)
    (hg : g.val = diagonal d) :
    (g*cycle)^3 = GeneralLinearGroup.scalar (Fin 3) g.det := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_mul,GeneralLinearGroup.coe_scalar,
    GeneralLinearGroup.val_det_apply,hg,Matrix.det_diagonal,Fin.prod_univ_three]
  change (diagonal d * !![0,0,1; 1,0,0; 0,1,0])^3 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ,Matrix.mul_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.sum_univ_three]
    <;> ring_nf
  simp

theorem diagonal_character (χ : GL (Fin 3) L →* ℝ≥0)
    (hs : ∀ a, χ (GeneralLinearGroup.scalar (Fin 3) a) = 1)
    (g : GL (Fin 3) L) (d : Fin 3 → L) (hg : g.val = diagonal d) : χ g = 1 := by
  have hc := congrArg χ (diagonal_cycle_cube (1 : GL (Fin 3) L) (fun _ => 1)
    (by rw [Units.val_one,diagonal_one]))
  rw [one_mul,map_pow,hs] at hc
  have hh := congrArg χ (diagonal_cycle_cube g d hg)
  rw [map_pow,map_mul,hs,mul_pow,hc,mul_one] at hh
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by decide : 3 ≠ 0)).mp hh

def signMatrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) L :=
  diagonal (fun j => if i=j then -1 else 1)

theorem signMatrix_sq (i : Fin 3) : signMatrix (L:=L) i * signMatrix i = 1 := by
  rw [signMatrix,diagonal_mul_diagonal]
  ext a b
  simp [diagonal_apply,Matrix.one_apply]
  split_ifs <;> simp

theorem transvection_twist (i j : Fin 3) (hij : i ≠ j) (a : L) :
    (Matrix.transvection i j a * signMatrix i)^2 = 1 := by
  have hs : signMatrix i * Matrix.transvection i j a =
      Matrix.transvection i j (-a) * signMatrix i := by
    ext x y
    rw [signMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal]
    simp only [Matrix.transvection,Matrix.single_apply,Matrix.add_apply,Matrix.one_apply]
    split_ifs <;> simp_all
  rw [pow_two,←mul_assoc,mul_assoc (Matrix.transvection i j a),hs,
    ←mul_assoc,transvection_mul_transvection_same i j hij,add_neg_cancel,transvection_zero,
    one_mul,signMatrix_sq]

theorem character_trivial (χ : GL (Fin 3) L →* ℝ≥0)
    (hs : ∀ a, χ (GeneralLinearGroup.scalar (Fin 3) a) = 1) (g : GL (Fin 3) L) :
    χ g = 1 := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ u : GL (Fin 3) L, u.val = M → χ u = 1) g.val g.det_ne_zero ?_ ?_ ?_ g rfl
  · intro d _ u hu
    exact diagonal_character χ hs u d hu
  · intro t u hu
    let s : GL (Fin 3) L := ⟨signMatrix t.i,signMatrix t.i,signMatrix_sq t.i,signMatrix_sq t.i⟩
    have he : (u*s)^2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_mul,hu]
      exact transvection_twist _ _ t.hij t.c
    have hc : χ s = 1 := diagonal_character χ hs s _ rfl
    have hh := congrArg χ he
    rw [map_pow,map_mul,hc,mul_one,map_one] at hh
    exact (pow_eq_one_iff_of_nonneg (by positivity) (by decide : 2 ≠ 0)).mp hh
  · intro A B hA hB ha hb u hu
    let a := GeneralLinearGroup.mk'' A (isUnit_iff_ne_zero.mpr hA)
    let b := GeneralLinearGroup.mk'' B (isUnit_iff_ne_zero.mpr hB)
    have he : u = a*b := Units.ext hu
    rw [he,map_mul,ha a rfl,hb b rfl,one_mul]

theorem projective_character (χ : (PGL(Fin 3,L))ᵐᵒᵖ →* ℝ≥0) (g : (PGL(Fin 3,L))ᵐᵒᵖ) :
    χ g = 1 := by
  let ψ : GL (Fin 3) L →* ℝ≥0 :=
    { toFun := fun a => χ (op (ProjGenLinGroup.mk a))
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul,op_mul,map_mul,mul_comm] }
  have hs (a : Lˣ) : ψ (GeneralLinearGroup.scalar (Fin 3) a) = 1 := by
    change χ (op (ProjGenLinGroup.mk _)) = _
    rw [ProjGenLinGroup.mk_scalar,op_one,map_one]
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [←op_unop g,←hu]
  exact character_trivial ψ hs u

end Unimodular

section RightHaar
variable {K : Type} [Field K] [NumberField K] (w : FinitePrime K)
variable [MeasurableSpace (LocalCubicPGL w)] [BorelSpace (LocalCubicPGL w)]

/-- The chart normalization is also invariant under right translations,
which occur in the cosets U g for an integral orbit. -/
instance groupHaar_right : (groupHaar w).IsMulRightInvariant := by
  let : LocallyCompactSpace (LocalCubicPGL w) := (integralCompact w).locallyCompactSpace_of_group
  let : (groupHaar w).Regular := by
    unfold groupHaar
    exact Measure.Regular.smul ENNReal.ofReal_ne_top
  constructor
  intro g
  have hr : ((groupHaar w).map (· * g)).Regular :=
    Measure.Regular.map (Homeomorph.mulRight g)
  have hc : Measure.modularCharacterFun g = 1 := projective_character Measure.modularCharacter g
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (groupHaar w)] at hc
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular ((groupHaar w).map (· * g)) (groupHaar w),
    hc,one_smul]

theorem groupHaar_right_coset (g : LocalCubicPGL w) :
    groupHaar w ((fun x => x*g) ⁻¹' (localCubicU w : Set (LocalCubicPGL w))) =
      ENNReal.ofReal (groupVolume w) := by
  rw [measure_preimage_mul_right,groupHaar_U]

theorem groupHaar_right_piece (g : LocalCubicPGL w) (n : ℕ) (hn : 1 ≤ n) (c : Cell w n) :
    groupHaar w ((fun x => x*g) ⁻¹' (Subtype.val '' piece w n c)) =
      localFieldVectorHaar w 8 (B w n c.2) := by
  rw [measure_preimage_mul_right,groupHaar_piece w n hn c]

end RightHaar

section IntegralLocus
variable {K : Type} [Field K] [NumberField K] (w : FinitePrime K)
variable (f : TernaryCubic (LocalField w))

def integralLocus : Set (LocalCubicPGL w) := {g | (g • f).IsLocalIntegral w}

def coset (q : LocalCubicAdmissible w f) : Set (LocalCubicPGL w) :=
  (fun g => g*q.out.val⁻¹) ⁻¹' (localCubicU w : Set (LocalCubicPGL w))

theorem coset_open (q : LocalCubicAdmissible w f) : IsOpen (coset w f q) :=
  (localCubicU_isOpen w).preimage (continuous_id.mul continuous_const)

theorem coset_subset (q : LocalCubicAdmissible w f) :
    coset w f q ⊆ integralLocus w f := by
  intro x hx
  have h := (localCubicU_integral_iff w (x*q.out.val⁻¹) hx (q.out.val • f)).mpr q.out.property
  rw [←mul_smul,inv_mul_cancel_right] at h
  exact h

theorem coset_mem_iff (q : LocalCubicAdmissible w f) (g : LocalCubicPGL w)
    (hg : (g • f).IsLocalIntegral w) :
    g ∈ coset w f q ↔ q = admissibleCosetMk (localCubicU w) f id (fun x => x.IsLocalIntegral w) g hg := by
  constructor
  · intro h
    refine (Quotient.out_eq q).symm.trans (Quotient.sound ?_)
    exact QuotientGroup.rightRel_apply.mpr h
  · intro h
    have he := Quotient.exact ((Quotient.out_eq q).trans h)
    exact QuotientGroup.rightRel_apply.mp he

theorem integral_partition :
    (⋃ q : LocalCubicAdmissible w f, coset w f q) = integralLocus w f ∧
      Pairwise (Function.onFun Disjoint (coset w f)) := by
  constructor
  · apply Set.Subset.antisymm (Set.iUnion_subset (coset_subset w f))
    intro g hg
    exact Set.mem_iUnion.mpr ⟨_,(coset_mem_iff w f _ g hg).mpr rfl⟩
  · intro q a hqa
    apply Set.disjoint_left.mpr
    intro g hq ha
    have hg := coset_subset w f q hq
    exact hqa (((coset_mem_iff w f q g hg).mp hq).trans ((coset_mem_iff w f a g hg).mp ha).symm)

theorem integralLocus_open : IsOpen (integralLocus w f) := by
  rw [←(integral_partition w f).1]
  exact isOpen_iUnion (coset_open w f)

theorem admissible_finite (hI : FisherCubicDiscriminantInvariant w) (hd : f.discriminant w ≠ 0) :
    Finite (LocalCubicAdmissible w f) := by
  cases isEmpty_or_nonempty (LocalCubicAdmissible w f) with
  | inl hem => infer_instance
  | inr h =>
    obtain ⟨q⟩ := h
    exact localCubicAdmissible_finite_of_arrival w hI f hd q.out.val q.out.property

variable [MeasurableSpace (LocalCubicPGL w)] [BorelSpace (LocalCubicPGL w)]

/-- The integral part of the orbit has parameter volume M_v times vol(U_v). -/
theorem groupHaar_integral (hI : FisherCubicDiscriminantInvariant w) (hd : f.discriminant w ≠ 0) :
    groupHaar w (integralLocus w f) =
      (Nat.card (admissibleCubicCosets w f) : ℝ≥0∞) * ENNReal.ofReal (groupVolume w) := by
  let := admissible_finite w f hI hd
  let : Fintype (LocalCubicAdmissible w f) := Fintype.ofFinite _
  obtain ⟨hu,hp⟩ := integral_partition w f
  have he (q : LocalCubicAdmissible w f) :
      groupHaar w (coset w f q) = ENNReal.ofReal (groupVolume w) :=
    groupHaar_right_coset w q.out.val⁻¹
  rw [←hu,measure_iUnion hp (fun q => (coset_open w f q).measurableSet),
    funext he,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ←Nat.card_eq_fintype_card,localCubicAdmissible_card]

theorem corrected_integral (hI : FisherCubicDiscriminantInvariant w) (hd : f.discriminant w ≠ 0)
    (g : LocalCubicPGL w) (hg : (g • f).IsLocalIntegral w) :
    (Nat.card (admissibleCubicCosets w f) : ℝ≥0∞)⁻¹ * groupHaar w (integralLocus w f) =
      ENNReal.ofReal (groupVolume w) := by
  let := admissible_finite w f hI hd
  let : Nonempty (LocalCubicAdmissible w f) :=
    ⟨admissibleCosetMk (localCubicU w) f id (fun x => x.IsLocalIntegral w) g hg⟩
  rw [groupHaar_integral w f hI hd,←mul_assoc,←localCubicAdmissible_card,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by finiteness),one_mul]

end IntegralLocus

section SolubleCalibration
open CubicKummer
variable {K : Type} [Field K] [NumberField K] (w : FinitePrime K)
variable (E : WeierstrassCurve (LocalField w)) [E.IsShortNF] [E.IsElliptic]

theorem soluble_discriminant (u : SolubleFiber E) : u.val.discriminant w ≠ 0 := by
  let : CharZero (LocalField w) := completionCharZero w
  rw [TernaryCubic.discriminant,ternaryCubic_discriminant_invariants,
    u.property.1,u.property.2.1,show -8*((-48*E.a₄)^3-(-864*E.a₆)^2) =
      221184*(4*E.a₄^3+27*E.a₆^2) by ring]
  exact mul_ne_zero (by norm_num) (CubicFlex.disc_ne E)

theorem soluble_arrival (hI : FisherCubicDiscriminantInvariant w)
    (hA : localValuation w E.a₄ ≤ 1) (hB : localValuation w E.a₆ ≤ 1)
    (u : SolubleFiber E) : ∃ g : LocalCubicPGL w, (g • u.val).IsLocalIntegral w := by
  obtain ⟨M,hM,h⟩ := TernaryCubic.soluble_integral_arrival w hI u.val u.property.2.2 E.a₄ E.a₆
    hA hB (CubicFlex.disc_ne E) u.property.1 u.property.2.1
  refine ⟨op (ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero M hM)),?_⟩
  rw [cubicProjective_smul_mk]
  exact h

variable [MeasurableSpace (LocalCubicPGL w)] [BorelSpace (LocalCubicPGL w)]

/-- The full arithmetic factor of an integral nonsingular invariant pair.
Each soluble orbit contributes its actual integral parameter volume divided
by its own local multiplicity and by the order of its stabilizer. -/
theorem soluble_integral_factor (hI : FisherCubicDiscriminantInvariant w) (hM : MattuckInput K)
    (hA : localValuation w E.a₄ ≤ 1) (hB : localValuation w E.a₆ ≤ 1) :
    ENNReal.ofReal ‖(36:LocalField w)‖ * (∑' o : SolubleOrbit E,
      (Nat.card (admissibleCubicCosets w o.out.val):ℝ≥0∞)⁻¹ *
      groupHaar w (integralLocus w o.out.val) *
      (Nat.card (stabilizer (LocalCubicPGL w) o.out.val):ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (factor w) := by
  have he (o : SolubleOrbit E) :
      (Nat.card (admissibleCubicCosets w o.out.val):ℝ≥0∞)⁻¹ *
        groupHaar w (integralLocus w o.out.val) = ENNReal.ofReal (groupVolume w) := by
    obtain ⟨g,hg⟩ := soluble_arrival w E hI hA hB o.out
    exact corrected_integral w o.out.val hI (soluble_discriminant w E o.out) g hg
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,←mul_assoc,←orbit_chart_factor w hI hM E 1 le_rfl,cell_volume w 1 le_rfl]
  rfl

end SolubleCalibration

section VectorWeight
open CubicLocalChange CubicArchVolume
variable {K : Type} [Field K] [NumberField K] (w : FinitePrime K)

theorem scaled_depth (z : LocalIntegers w) (u : LocalField w) (d m : ℕ)
    (hz : (z:LocalField w) = 6^d * u) :
    z ∈ localResidueIdeal w (d*(localNatOrder w 6+m)) ↔
      localValuation w u ≤ residueThreshold (d*m) := by
  have h6 : localValuation w (6:LocalField w) = residueThreshold (localNatOrder w 6) := by
    have h : (6:LocalIntegers w) ≠ 0 := localNatCast_ne_zero w (by decide : (6:ℕ) ≠ 0)
    have he := localNatOrder_val w 6 h
    change localValuation w ((LocalIntegers w).subtype 6) = _ at he
    rwa [map_ofNat] at he
  rw [mem_localResidueIdeal,hz,map_mul,map_pow,h6,residueThreshold_pow,Nat.mul_add,
    ←residueThreshold_mul,mul_le_mul_iff_right₀
      (show 0 < residueThreshold (d*localNatOrder w 6) from WithZero.exp_pos)]

theorem vector_depth (x : Fin 10 → LocalIntegers w) (m : ℕ) :
    ternaryCubicExplicitInvariantPair.localVectorDepth w (localNatOrder w 6+m) x ↔
      vectorPair w x ∈ quarticLocalPairDepth w m := by
  have hA : (LocalIntegers w).subtype (ternaryCubicExplicitInvariantPair.evalA x) =
      6^4 * vectorPair w x 0 := by
    rw [ternaryCubicExplicitInvariantPair.evalA_map]
    change _ = 6^4 * (ternaryCubicExplicitInvariantPair.evalA ((LocalIntegers w).subtype ∘ x) / 6^4)
    rw [mul_div_cancel₀ _ (by norm_num : (6:LocalField w)^4 ≠ 0)]
    rfl
  have hB : (LocalIntegers w).subtype (ternaryCubicExplicitInvariantPair.evalB x) =
      6^6 * vectorPair w x 1 := by
    rw [ternaryCubicExplicitInvariantPair.evalB_map]
    change _ = 6^6 * (ternaryCubicExplicitInvariantPair.evalB ((LocalIntegers w).subtype ∘ x) / 6^6)
    rw [mul_div_cancel₀ _ (by norm_num : (6:LocalField w)^6 ≠ 0)]
    rfl
  rw [IntegralInvariantDiscriminant.localVectorDepth,scaled_depth w _ _ 4 m hA,
    scaled_depth w _ _ 6 m hB]
  rfl

theorem vector_pair_discriminant (x : Fin 10 → LocalIntegers w) :
    (cubicLocalVectorModel w x).discriminant w =
      221184 * quarticLocalPairDiscriminant w (vectorPair w x) := by
  let z := (LocalIntegers w).subtype ∘ x
  rw [TernaryCubic.discriminant,cubicLocalVectorModel,TernaryCubic.coordinates_ofCoordinates]
  change ternaryCubicDiscriminant z = 221184 *
    (4*(ternaryCubicExplicitInvariantPair.evalA z / 6^4)^3 +
     27*(ternaryCubicExplicitInvariantPair.evalB z / 6^6)^2)
  rw [ternaryCubic_discriminant_invariants,(ternaryCubicExplicitInvariant_eval _).1,
    (ternaryCubicExplicitInvariant_eval _).2]
  ring

theorem vector_discriminant_iff (x : Fin 10 → LocalIntegers w) :
    ternaryCubicDeltaStarData.eval x ≠ 0 ↔
      quarticLocalPairDiscriminant w (vectorPair w x) ≠ 0 := by
  have hi := cubicLocalVectorModel_integral w x
  have he := (cubicLocalVectorModel w x).localIntegralDiscriminant_map w hi
  rw [cubicLocalVectorModel_integralCoeffs w x hi,vector_pair_discriminant] at he
  have hh : (ternaryCubicDiscriminant x:LocalIntegers w) ≠ 0 ↔
      ((ternaryCubicDiscriminant x:LocalIntegers w) : LocalField w) ≠ 0 :=
    ⟨fun h he => h (Subtype.ext he),fun h he => h (by rw [he,ZeroMemClass.coe_zero])⟩
  rw [ternaryCubicDeltaStar_eval,mul_ne_zero_iff,hh,he,mul_ne_zero_iff]
  simp

theorem vector_base_iff (a : IntegralContent K) (x : Fin 10 → LocalIntegers w) :
    vectorPair w x ∈ quarticLocalInvariantBase w (contentAt a w).toNat ↔
      ternaryCubicDeltaStarData.eval x ≠ 0 ∧ cubicVectorContent w a x := by
  dsimp only [cubicVectorContent]
  rw [Nat.add_assoc,vector_depth,vector_depth,vector_discriminant_iff,and_comm]
  rfl

theorem weight_zero_outside (a : IntegralContent K) (x : Fin 10 → LocalIntegers w)
    (h : vectorPair w x ∉ quarticLocalInvariantBase w (contentAt a w).toNat) :
    cubicVectorPlaceWeight w a x = 0 := by
  apply ite_eq_right
  exact fun hx => h ((vector_base_iff w a x).mpr ⟨hx.1,hx.2.1⟩)

theorem weight_eq_of_orbit (a : IntegralContent K) (x : Fin 10 → LocalIntegers w)
    (h : vectorPair w x ∈ quarticLocalInvariantBase w (contentAt a w).toNat)
    (f : TernaryCubic (LocalField w)) (hp : f.HasPoint)
    (g : LocalCubicPGL w) (hg : cubicLocalVectorModel w x = g • f) :
    cubicVectorPlaceWeight w a x = 1 / (Nat.card (LocalCubicAdmissible w f):ℝ) := by
  obtain ⟨hd,hc⟩ := (vector_base_iff w a x).mp h
  have hs : (cubicLocalVectorModel w x).HasPoint := by
    obtain ⟨M,hM⟩ := ProjGenLinGroup.mk_surjective g.unop
    rw [hg,←show op (ProjGenLinGroup.mk M) = g from unop_injective hM,cubicProjective_smul_mk]
    exact hp.transform _ M.det_ne_zero
  have hq : Nat.card (admissibleCubicCosets w (cubicLocalVectorModel w x)) =
      Nat.card (LocalCubicAdmissible w f) := by
    rw [←localCubicAdmissible_card,hg]
    exact Nat.card_congr (AdmissibleCoset.translateEquiv (localCubicU w) g f
      (fun z => z.IsLocalIntegral w))
  rw [←hq]
  exact ite_eq_left ⟨hd,hc,hs⟩

theorem vectorPair_measurable : Measurable (vectorPair w) :=
  pair_continuous.measurable.comp
    (show Measurable (fun x : Fin 10 → LocalIntegers w => fun i => (x i : LocalField w)) by fun_prop)

def baseSet (a : IntegralContent K) := quarticLocalInvariantBase w (contentAt a w).toNat

def weight (a : IntegralContent K) (x : Fin 10 → LocalIntegers w) :=
  ENNReal.ofReal (cubicVectorPlaceWeight w a x)

def Patches (a : IntegralContent K) : Prop :=
  ∀ p ∈ baseSet w a, ∃ V : Set (Fin 2 → LocalField w),
    IsOpen V ∧ p ∈ V ∧ V ⊆ baseSet w a ∧
    Measure.map (vectorPair w) (((localVectorHaar w 10).restrict (vectorPair w ⁻¹' V)).withDensity
      (weight w a)) = ENNReal.ofReal (CubicLocalCalibration.factor w) •
        (localFieldVectorHaar w 2).restrict V

theorem map_of_patches (a : IntegralContent K) (h : Patches w a) :
    Measure.map (vectorPair w) ((localVectorHaar w 10).withDensity (weight w a)) =
      ENNReal.ofReal (CubicLocalCalibration.factor w) •
        (localFieldVectorHaar w 2).restrict (baseSet w a) := by
  refine map_withDensity_eq_of_open_patches _ _ _ (vectorPair_measurable w) _
    (quarticLocalInvariantBase_isOpen w _) _ ?_ h
  intro x hx
  rw [weight,weight_zero_outside w a x hx,ENNReal.ofReal_zero]

theorem map_cut_of_patches (a : IntegralContent K) (h : Patches w a)
    {D : Set (Fin 2 → LocalField w)} (hD : MeasurableSet D) :
    Measure.map (vectorPair w)
      (((localVectorHaar w 10).restrict (vectorPair w ⁻¹' D)).withDensity (weight w a)) =
      ENNReal.ofReal (CubicLocalCalibration.factor w) •
        (localFieldVectorHaar w 2).restrict (D ∩ baseSet w a) := by
  rw [←map_withDensity_restrict_eq _ _ (vectorPair_measurable w) _ hD,
    map_of_patches w a h,Measure.restrict_smul,Measure.restrict_restrict hD]

end VectorWeight

end SelmerRank.CubicLocalCalibration
