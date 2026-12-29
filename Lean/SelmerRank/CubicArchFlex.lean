import SelmerRank.CubicPointNormal
import SelmerRank.CubicSectionBridge
import SelmerRank.GraphContactCount
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000

noncomputable section
open Matrix NumberField Filter MulOpposite
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.TernaryCubic
namespace ArchFlex

variable {F : Type} [Field F]

/-- Write t=x-p and intersect the slope model with t=u y+u²-3u(u+k).
Triple contact at y=u+k gives 3u k²=C and L k=-3M. -/
def contactC (p q u : F) : F := u^3-3*p*u-2*q
def contactL (p q u : F) : F := 26*u^3-24*p*u+2*q
def contactM (A p q u : F) : F := 5*u^4-12*p*u^2-4*q*u+3*p^2+A

def Contact (A p q : F) : Prop :=
  ∃ u k : F, u ≠ 0 ∧ 3*u*k^2 = contactC p q u ∧ contactL p q u*k = -3*contactM A p q u

open Polynomial in
def eliminant (A p q : F) : F[X] :=
  27*X*(5*X^4-12*C p*X^2-4*C q*X+3*(C p)^2+C A)^2 -
    (X^3-3*C p*X-2*C q)*(26*X^3-24*C p*X+2*C q)^2

theorem eliminant_eval (A p q u : F) :
    (eliminant A p q).eval u =
      27*u*(contactM A p q u)^2-contactC p q u*(contactL p q u)^2 := by
  simp [eliminant,contactM,contactC,contactL]

theorem eliminant_zero (A p q : F) : (eliminant A p q).eval 0 = 8*q^3 := by
  rw [eliminant_eval]
  unfold contactC contactL
  ring

variable [CharZero F]

theorem eliminant_leading (A p q : F) :
    0 < (eliminant A p q).degree ∧ (eliminant A p q).leadingCoeff = -1 := by
  have hd : (eliminant A p q).natDegree = 9 := by unfold eliminant; compute_degree!
  refine ⟨Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd]; decide),?_⟩
  rw [Polynomial.leadingCoeff,hd]
  unfold eliminant
  compute_degree!

/-- When L vanishes, the eliminant still forces M=0. We then need a
square root of C/(3u), which requires a separate sign check over the reals. -/
theorem contact_of_root (A p q u : F) (hu : u ≠ 0)
    (he : (eliminant A p q).eval u = 0)
    (hs : ∃ k : F, k^2 = contactC p q u / (3*u)) : Contact A p q := by
  rw [eliminant_eval] at he
  by_cases hL : contactL p q u = 0
  · rw [hL,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at he
    have hm : contactM A p q u = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left
        (mul_ne_zero (by norm_num : (27:F) ≠ 0) hu))
    obtain ⟨k,hk⟩ := hs
    refine ⟨u,k,hu,?_,by rw [hm,hL,mul_zero,zero_mul]⟩
    rw [hk]
    field_simp
  refine ⟨u,-3*contactM A p q u/contactL p q u,hu,?_,?_⟩
  · field_simp
    linear_combination he
  · field_simp

theorem contact_complex (A p q : ℂ) (hq : q ≠ 0) : Contact A p q := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (eliminant A p q) (eliminant_leading A p q).1.ne'
  have hn : u ≠ 0 := by
    intro hz
    rw [Polynomial.IsRoot.def,hz,eliminant_zero] at hu
    exact mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) (pow_ne_zero _ hq) hu
  exact contact_of_root A p q u hn hu (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))

theorem eliminant_nonneg (A p q u : ℝ) (hu : 0 ≤ u) (hc : contactC p q u ≤ 0) :
    0 ≤ (eliminant A p q).eval u := by
  rw [eliminant_eval]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)).trans (by positivity))

/-- Subtract min(C,0) before applying the intermediate value theorem.
For nonnegative u, this excludes all spurious real zeros with C<0. -/
theorem contact_real_pos (A p q : ℝ) (hq : 0 < q) : Contact A p q := by
  obtain ⟨hd,hl⟩ := eliminant_leading A p q
  have ht := (eliminant A p q).tendsto_atBot_of_leadingCoeff_nonpos hd (by rw [hl]; norm_num)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_atBot 0)).exists
  have hbc : 0 ≤ contactC p q b := by
    by_contra! hn
    exact hb'.not_ge (eliminant_nonneg A p q b hb.le hn.le)
  let f := fun u : ℝ => (eliminant A p q).eval u - min (contactC p q u) 0
  have hcont : Continuous f :=
    (eliminant A p q).continuous.sub (Continuous.min (by unfold contactC; fun_prop) continuous_const)
  have hf : 0 < f 0 := by
    unfold f
    rw [eliminant_zero]
    exact sub_pos.mpr ((min_le_right _ _).trans_lt (by positivity))
  have hfb : f b < 0 := by
    unfold f
    rwa [min_eq_right hbc,sub_zero]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hb.le hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f b) (f 0) from ⟨hfb.le,hf.le⟩)
  have hun : u ≠ 0 := fun h => hf.ne' (h ▸ he)
  have hc : 0 ≤ contactC p q u := by
    by_contra! hn
    exact (sub_pos.mpr (hn.trans_le (eliminant_nonneg A p q u hu.1 hn.le))).ne'
      (by simpa only [f,min_eq_left hn.le] using he)
  unfold f at he
  rw [min_eq_right hc,sub_zero] at he
  exact contact_of_root A p q u hun he ⟨_,Real.sq_sqrt (div_nonneg hc
    (mul_nonneg (by norm_num) hu.1))⟩

theorem contact_real (A p q : ℝ) (hq : q ≠ 0) : Contact A p q := by
  rcases lt_or_gt_of_ne hq with hn|hp
  · obtain ⟨u,k,hu,hc,hl⟩ := contact_real_pos A p (-q) (neg_pos.mpr hn)
    refine ⟨-u,-k,neg_ne_zero.mpr hu,?_,?_⟩
    · unfold contactC at hc ⊢
      linear_combination -hc
    · unfold contactL contactM at hl ⊢
      linear_combination hl
  · exact contact_real_pos A p q hp

omit [CharZero F] in
theorem contact_of_equiv {F' : Type} [Field F'] (e : F ≃+* F') (A p q : F)
    (h : Contact (e A) (e p) (e q)) : Contact A p q := by
  obtain ⟨u,k,hu,hc,hl⟩ := h
  refine ⟨e.symm u,e.symm k,(map_ne_zero_iff _ e.symm.injective).mpr hu,?_,?_⟩
  · apply e.injective
    simpa [contactC,map_ofNat] using hc
  · apply e.injective
    simpa [contactM,contactL,map_ofNat] using hl

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem contact_arch (v : InfinitePlace K) (A p q : v.Completion) (hq : q ≠ 0) :
    Contact A p q := by
  rcases v.isReal_or_isComplex with hr|hc
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    exact contact_of_equiv e A p q (contact_real _ _ _ ((map_ne_zero_iff _ e.injective).mpr hq))
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    exact contact_of_equiv e A p q (contact_complex _ _ _ ((map_ne_zero_iff _ e.injective).mpr hq))

/-- The first column is the flex, the second is its tangent direction. -/
theorem contact_transform (A p q : F) (h : Contact A p q) :
    ∃ (g : Matrix (Fin 3) (Fin 3) F) (c u k : F), g.det ≠ 0 ∧ u ≠ 0 ∧
      (slopeModel A p q).transform g = ofCoordinates ![0,0,-c,0,-2*k,1,-u,-1,0,0] := by
  obtain ⟨u,k,hu,hc,hl⟩ := h
  let g := !![p-u^2-2*u*k,u,1;u+k,1,0;1,0,0]
  have hg : g.det = -1 := by simp [g,Matrix.det_fin_three]
  refine ⟨g,3*u^2+6*u*k+k^2-3*p,u,k,hg.trans_ne (neg_ne_zero.mpr one_ne_zero),hu,?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,slopeModel_eval,evalAt_ofCoordinates]
  simp [g]
  unfold contactC at hc
  unfold contactL contactM at hl
  linear_combination (x^2*(y+(3*u+2*k/3)*x))*hc + (x^3/3)*hl

theorem contact_normalize (c u k : F) (hc : c ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      (ofCoordinates ![0,0,-c,0,-2*k,1,-u,-1,0,0]).transform g =
        pointed 0 (-c*u) (k^2-c) (-k) (1/4) := by
  let g := !![c⁻¹,-k/c,1/(2*c);0,1,0;0,0,1]
  have hg : g.det = c⁻¹ := by simp [g,Matrix.det_fin_three]
  refine ⟨g,hg.trans_ne (inv_ne_zero hc),?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,evalAt_ofCoordinates,pointed_eval]
  simp [g]
  field_simp
  ring

theorem slope_zero_transform (A p : F) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      (slopeModel A p 0).transform g = pointed 0 (3*p^2+A) (3*p) 1 0 := by
  let g := !![0,p,1;(-1:F),0,0;0,1,0]
  have hg : g.det = -1 := by simp [g,Matrix.det_fin_three]
  refine ⟨g,hg.trans_ne (neg_ne_zero.mpr one_ne_zero),?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,slopeModel_eval,pointed_eval]
  simp [g]
  ring

theorem slope_arch_pointed (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (v : InfinitePlace K) (A p q : v.Completion)
    (hd : ternaryCubicDiscriminant (slopeModel A p q).coordinates ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) v.Completion, g.det ≠ 0 ∧
      ∃ h i j l : v.Completion, (slopeModel A p q).transform g = pointed 0 h i j l := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  by_cases hq : q = 0
  · subst q
    obtain ⟨g,hg,he⟩ := slope_zero_transform A p
    exact ⟨g,hg,_,_,_,_,he⟩
  obtain ⟨g,c,u,k,hg,_,he⟩ := contact_transform A p q (contact_arch v A p q hq)
  have hc : c ≠ 0 := by
    intro h
    have hn := (transform_disc v₀ hInv (slopeModel A p q) g hg).trans_ne hd
    rw [he,coordinates_ofCoordinates,h,neg_zero] at hn
    exact hn (ternaryCubicDiscriminant_zero_first _ rfl rfl rfl)
  obtain ⟨w,hw,hw'⟩ := contact_normalize c u k hc
  exact ⟨g*w,by rw [det_mul]; exact mul_ne_zero hg hw,_,_,_,_,
    by rw [←transform_mul,he]; exact hw'⟩

end ArchFlex

variable {K : Type} [Field K] [NumberField K]

theorem slope_arch_section (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (v : InfinitePlace K) (A B p q : v.Completion) (hD : 4*A^3+27*B^2 ≠ 0)
    (he : q^2 = p^3+A*p+B) :
    ∃ g : GL (Fin 3) v.Completion,
      (slopeModel A p q).transform g.val = ofCoordinates (ternaryCubicWeierstrass A B) := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  obtain ⟨ha,hb⟩ := slopeModel_invariants A p q
  rw [show q^2-p^3-A*p = B by linear_combination he] at hb
  have hd : ternaryCubicDiscriminant (slopeModel A p q).coordinates ≠ 0 := by
    rw [ternaryCubic_discriminant_invariants,ha,hb,show
      -8*((-48*A)^3-(-864*B)^2) = 221184*(4*A^3+27*B^2) by ring]
    exact mul_ne_zero (by norm_num) hD
  obtain ⟨g,hg,h,i,j,l,hg'⟩ := ArchFlex.slope_arch_pointed v₀ hInv v A p q hd
  have hh : h ≠ 0 := by
    intro hz
    have hn := (transform_disc v₀ hInv (slopeModel A p q) g hg).trans_ne hd
    rw [hg',pointed,coordinates_ofCoordinates] at hn
    exact hn (ternaryCubicDiscriminant_zero_line _ rfl rfl rfl hz)
  obtain ⟨w,hw,A',B',hw'⟩ := flex_normalize h i j l hh
  have hn : (g*w).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hg hw
  have ht : (slopeModel A p q).transform (g*w) = ofCoordinates (ternaryCubicWeierstrass A' B') := by
    rw [←transform_mul,hg',hw']
  obtain ⟨h4,h6⟩ := ternaryCubicTransform_c4c6 v₀ hInv (slopeModel A p q) (g*w) hn
  rw [ht,coordinates_ofCoordinates,ternaryCubic_c4_section,ha] at h4
  rw [ht,coordinates_ofCoordinates,ternaryCubic_c6_section,hb] at h6
  have ha' : A'=A := mul_left_cancel₀ (by norm_num : (-48:v.Completion) ≠ 0) h4
  have hb' : B'=B := mul_left_cancel₀ (by norm_num : (-864:v.Completion) ≠ 0) h6
  rw [ha',hb'] at ht
  exact ⟨GeneralLinearGroup.mkOfDetNeZero (g*w) hn,ht⟩

theorem soluble_arch_section (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (v : InfinitePlace K) (f : TernaryCubic v.Completion) (hp : f.HasPoint)
    (A B : v.Completion) (hD : 4*A^3+27*B^2 ≠ 0)
    (ha : ternaryCubic_c4 f.coordinates = -48*A)
    (hb : ternaryCubic_c6 f.coordinates = -864*B) :
    ∃ g : GL (Fin 3) v.Completion,
      f.transform g.val = ofCoordinates (cubicWeierstrassCoordinates A B) := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  obtain ⟨g,hg,he⟩ := soluble_shortModel v₀ hInv f hp A B hD ha hb
  let G := GeneralLinearGroup.mkOfDetNeZero g hg
  obtain ⟨s,hs⟩ := cubicSection_sign A B
  rcases he with h|⟨p,q,hpq,h⟩
  · refine ⟨G*s,?_⟩
    rw [Units.val_mul,←transform_mul,show G.val = g from rfl,h,hs]
  obtain ⟨w,hw⟩ := slope_arch_section v₀ hInv v A B p q hD hpq
  refine ⟨G*w*s,?_⟩
  rw [Units.val_mul,Units.val_mul,←transform_mul,←transform_mul,show G.val = g from rfl,h,hw,hs]

end SelmerRank.TernaryCubic

namespace SelmerRank
open CubicSiegel

variable {K : Type} [Field K] [NumberField K]

/-- Local solubility gives the normalized representative at all archimedean places. -/
theorem cubicSolubleArchSection_normalized (v₀ : FinitePrime K)
    (hInv : FisherCubicDiscriminantInvariant v₀) (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) (hp : ∀ v, (archEmbed f v).HasPoint) :
    ∃ u : CubicArchGroup K, u • (fun v : InfinitePlace K => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.1)
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.2))) = archEmbed f := by
  let p := cubicNormalizedPair f hd
  have h (v : InfinitePlace K) : ∃ g : GL (Fin 3) v.Completion,
      (archEmbed f v).transform g.val = TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates
        (algebraMap K v.Completion p.val.1) (algebraMap K v.Completion p.val.2)) := by
    let φ := algebraMap K v.Completion
    apply TernaryCubic.soluble_arch_section v₀ hInv v _ (hp v)
    · have hn := (map_ne_zero_iff φ φ.injective).mpr p.property
      simpa only [map_add,map_mul,map_pow,map_ofNat] using hn
    · rw [archEmbed,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c4_map]
      have ha : ternaryCubic_c4 f.coordinates = -48*p.val.1 := by
        simp only [p,cubicNormalizedPair,(ternaryCubicExplicitInvariant_eval _).1]
        ring
      rw [ha,map_mul,map_neg,map_ofNat]
    · rw [archEmbed,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c6_map]
      have hb : ternaryCubic_c6 f.coordinates = -864*p.val.2 := by
        simp only [p,cubicNormalizedPair,(ternaryCubicExplicitInvariant_eval _).2]
        ring
      rw [hb,map_mul,map_neg,map_ofNat]
  choose g hg using h
  let u : CubicArchGroup K := fun v => op (ProjGenLinGroup.mk (g v))
  refine ⟨u⁻¹,?_⟩
  apply inv_smul_eq_iff.mpr
  funext v
  exact (hg v).symm.trans (cubicProjective_smul_mk (g v) _).symm

namespace TernaryCubic

open Polynomial

theorem ArchFlex.root_of_map {F F' : Type} [Field F] [Field F'] (e : F ≃+* F') (P : F[X])
    (h : ∃ x, (P.map e.toRingHom).IsRoot x) : ∃ x, P.IsRoot x := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,rfl⟩ := e.surjective x
  refine ⟨y,?_⟩
  change (P.map e.toRingHom).eval (e.toRingHom y) = 0 at hx
  rw [eval_map_apply] at hx
  exact (map_eq_zero_iff e.toRingHom e.injective).mp hx

omit [NumberField K] in
theorem ArchFlex.root_arch (v : InfinitePlace K) (P : Polynomial v.Completion) (hP : P.natDegree=3) :
    ∃ x, P.IsRoot x := by
  rcases v.isReal_or_isComplex with hr|hc
  · apply root_of_map (InfinitePlace.Completion.ringEquivRealOfIsReal hr)
    apply IsRealClosed.exists_isRoot_of_odd_natDegree
    rw [natDegree_map,hP]
    exact ⟨1,rfl⟩
  · apply root_of_map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)
    apply IsAlgClosed.exists_root
    exact (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map,hP]; decide)).ne'

omit [NumberField K] in
/-- Every ternary cubic has a point on z=0 over an archimedean completion. -/
theorem hasPoint_arch (v : InfinitePlace K) (f : TernaryCubic v.Completion) : f.HasPoint := by
  by_cases ha : f.coordinates 0 = 0
  · refine ⟨![1,0,0],fun h => one_ne_zero (congrFun h 0),?_⟩
    change f.evalAt 1 0 0 = 0
    simp [evalAt_eq,ha]
  let a := f.coordinates
  let P := C (a 0)*X^3 + C (a 1)*X^2 + C (a 3)*X + C (a 6)
  obtain ⟨x,hx⟩ := ArchFlex.root_arch v P (natDegree_cubic ha)
  refine ⟨![x,1,0],fun h => one_ne_zero (congrFun h 1),?_⟩
  change f.evalAt x 1 0 = 0
  simpa [evalAt_eq,IsRoot.def,P,a] using hx

end TernaryCubic

theorem cubicArchSection_normalized (v₀ : FinitePrime K)
    (hInv : FisherCubicDiscriminantInvariant v₀) (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    ∃ u : CubicArchGroup K, u • (fun v : InfinitePlace K => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.1)
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.2))) = archEmbed f :=
  cubicSolubleArchSection_normalized v₀ hInv f hd (fun v => TernaryCubic.hasPoint_arch v _)

open MulAction MeasureTheory
open scoped ENNReal Pointwise

theorem cubicNormalizedArchSectionMass (hO : CubicOrrSiegelCoverInput K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (a : IntegralContent K) (ha : contentIdeal (cubicNormalizedPair f hd) = (a.val : NFFractionalIdeal K))
    (hs : ∀ v, (cubicAdelicModel f v).HasPoint)
    (W : Set (CubicArchGroup K)) (hW : MeasurableSet W) (hw : W⁻¹ = W) :
    ∃ F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q),
      (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, ∑' x : CubicBetaIntegralPoint q f,
        ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
          cubicArchWindowWeight (fun v => TernaryCubic.ofCoordinates
            (cubicWeierstrassCoordinates (algebraMap K v.Completion (cubicNormalizedPair f hd).val.1)
              (algebraMap K v.Completion (cubicNormalizedPair f hd).val.2)))
            (archEmbed x.val) g W ∂cubicArchHaarMeasure K) =
        cubicArchHaarMeasure K W / (Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f):ℝ≥0∞) := by
  obtain ⟨v₀⟩ := finitePrime_nonempty (K := K)
  obtain ⟨u,hu⟩ := cubicArchSection_normalized v₀ (hInv v₀) f hd
  exact cubicArchSectionMass hO hInv f hd a ha hs _ _ u hu W hW hw

end SelmerRank
