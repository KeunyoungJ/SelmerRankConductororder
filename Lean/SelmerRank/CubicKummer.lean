import SelmerRank.CubicDescent
import SelmerRank.QuarticMattuckMass
import SelmerRank.ShortTriplingSurjective
import SelmerRank.Kummer

/-! The slope model attached to an affine point P has a section transporter
over every characteristic zero field where 3R=P. The marked point [1,0,0]
on the slope model lifts to R, fixing the sign of the Kummer cocycle. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
noncomputable section
open Matrix MulOpposite MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.CubicKummer
open CubicFlex TernaryCubic
variable {F : Type} [Field F]

/-- Tangent coordinates in the Weierstrass plane, with R=(r,s). -/
def frame (r s m t a b : F) : Matrix (Fin 3) (Fin 3) F :=
  !![r, r*a+t, r*b+t*(a+m);
     s, s*a+m*t, s*b+m*t*(a+m)+(3*r-m^2)*t;
     1, a, b]

theorem frame_det (r s m t a b : F) : (frame r s m t a b).det = (3*r-m^2)*t^2 := by
  simp [frame,Matrix.det_fin_three]
  ring

theorem tangent_identity (A B r s m L T V : F) (hr : s^2 = r^3 + A*r+B)
    (hm : 2*s*m = 3*r^2+A) :
    form A B (r*L+T) (s*L+m*T+V) L =
      (3*r-m^2)*T^2*L + T^3 - 2*s*V*L^2 - 2*m*T*V*L - V^2*L := by
  unfold form
  linear_combination -L^3*hr - T*L^2*hm

variable [CharZero F]

/-- With m the tangent slope at R=(r,s), D is the difference x(R)-x(2R).
For aD=-2s the slope through R and 2R is -(a+m). The coordinates p,q
are those of 3R, as checked by the group law in `frame_of_third`. -/
theorem slope_identity (A r s m a X Y Z : F)
    (hm : 2*s*m = 3*r^2+A) (ha : a*(3*r-m^2) = -2*s) :
    let D := 3*r-m^2
    let t := 2*s
    let p := r+a*(a+2*m)
    let q := (a+m)*(p-r)-s
    let L := X+a*Y+(a*(a+m)-r)*Z
    let T := t*Y+t*(a+m)*Z
    let V := D*t*Z
    D*T^2*L+T^3-2*s*V*L^2-2*m*T*V*L-V^2*L =
      D*t^2*((X-p*Z)*Y^2 - 2*q*Y*Z^2-X^2*Z-p*X*Z^2-(p^2+A)*Z^3) := by
  have hA : A=2*s*m-3*r^2 := by linear_combination -hm
  have hs : s= -a*(3*r-m^2)/2 := by linear_combination ha/2
  dsimp only
  rw [hA,hs]
  ring

theorem frame_spec (A B r s m a : F) (hr : s^2 = r^3 + A*r+B)
    (hm : 2*s*m = 3*r^2+A) (ha : a*(3*r-m^2) = -2*s)
    (hs : s ≠ 0) (hD : 3*r-m^2 ≠ 0) :
    let p := r+a*(a+2*m)
    let q := (a+m)*(p-r)-s
    (sectionModel A B).transform (frame r s m (2*s) a (a*(a+m)-r)) = slopeModel A p q := by
  dsimp only
  apply eq_of_evalAt
  intro X Y Z
  rw [evalAt_transform,frame_det,section_eval,slopeModel_eval]
  have hd : (3*r-m^2)*(2*s)^2 ≠ 0 := mul_ne_zero hD (pow_ne_zero _ (mul_ne_zero (by norm_num) hs))
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd]
  let L := X+a*Y+(a*(a+m)-r)*Z
  let T := (2*s)*Y+(2*s)*(a+m)*Z
  let V := (3*r-m^2)*(2*s)*Z
  refine Eq.trans ?_ ((tangent_identity A B r s m L T V hr hm).trans
    (slope_identity A r s m a X Y Z hm ha))
  congr 1 <;> simp [frame,L,T,V] <;> ring

/-- A vertical tangent, including every nonzero point of order two. -/
def vertical (r t : F) : Matrix (Fin 3) (Fin 3) F :=
  !![r,0,t-r^2;0,t,0;1,0,-r]

omit [CharZero F] in
theorem vertical_det (r t : F) : (vertical r t).det = -t^2 := by
  simp [vertical,Matrix.det_fin_three]
  ring

theorem vertical_spec (A B r : F) (hr : r^3+A*r+B=0) (ht : 3*r^2+A ≠ 0) :
    (sectionModel A B).transform (vertical r (3*r^2+A)) = slopeModel A r 0 := by
  apply eq_of_evalAt
  intro X Y Z
  rw [evalAt_transform,vertical_det,section_eval,slopeModel_eval]
  have hd := neg_ne_zero.mpr (pow_ne_zero 2 ht)
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd]
  simp [vertical,form]
  linear_combination (X-r*Z)^3 * hr

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def pointModel : W.toAffine.Point → TernaryCubic F
  | .zero => sectionModel W.a₄ W.a₆
  | .some p q _ => slopeModel W.a₄ p q

/-- The first column is normalized, so the marked point goes to R
even before passing from GL to the projective group. -/
theorem frame_of_third (r s : F) (hr : W.toAffine.Nonsingular r s)
    (hn : 3 • Affine.Point.some r s hr ≠ 0) :
    ∃ h : GL (Fin 3) F, (sectionModel W.a₄ W.a₆).transform h.val =
      pointModel W (3 • Affine.Point.some r s hr) ∧
        (fun i => h.val i 0) = ![r,s,1] := by
  by_cases hs : s = 0
  · subst s
    have hz : shortRhs W r = 0 := by rw [←shortPoint_equation W r 0 hr]; ring
    have ht : 3*r^2+W.a₄ ≠ 0 := shortRhs_tangent_no_common W r hz
    have hd : (vertical r (3*r^2+W.a₄)).det ≠ 0 := by
      rw [vertical_det]
      exact neg_ne_zero.mpr (pow_ne_zero 2 ht)
    refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd,?_,?_⟩
    · rw [show 3 • Affine.Point.some r 0 hr = _ from succ_nsmul _ 2,
        shortPoint_double_zero_of_y_zero W r 0 hr rfl,zero_add,pointModel]
      exact vertical_spec W.a₄ W.a₆ r hz ht
    · funext i
      fin_cases i <;> rfl
  let m := shortTangentNumerator W r / (2*s)
  let u := m^2-2*r
  let v := m*(r-u)-s
  obtain ⟨h₂,h₂'⟩ := shortPoint_double_formula W r s hr hs
  change W.toAffine.Nonsingular u v at h₂
  change 2 • Affine.Point.some r s hr = Affine.Point.some u v h₂ at h₂'
  have hp : shortPsi3 W r ≠ 0 := fun he => hn (shortPoint_triple_zero_of_psi_zero W r s hr he)
  have hg : shortRhs W r ≠ 0 := by rw [←shortPoint_equation W r s hr]; exact pow_ne_zero 2 hs
  have hu : u-r ≠ 0 := by
    rw [show u-r = -shortPsi3 W r/(4*shortRhs W r) from shortPoint_double_xdiff W r s hr hs]
    exact div_ne_zero (neg_ne_zero.mpr hp) (mul_ne_zero (by norm_num) hg)
  have hD : 3*r-m^2 ≠ 0 := by
    rw [show 3*r-m^2 = -(u-r) by unfold u; ring]
    exact neg_ne_zero.mpr hu
  let a := (-2*s)/(3*r-m^2)
  have ha : a*(3*r-m^2) = -2*s := div_mul_cancel₀ _ hD
  have hm : 2*s*m = 3*r^2+W.a₄ := by unfold m shortTangentNumerator; field_simp
  let g := frame r s m (2*s) a (a*(a+m)-r)
  have hd : g.det ≠ 0 := by
    rw [show g = _ from rfl,frame_det]
    exact mul_ne_zero hD (pow_ne_zero _ (mul_ne_zero (by norm_num) hs))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero g hd,?_,?_⟩
  · obtain ⟨h₃,h₃'⟩ := shortPoint_add_formula W u v r s h₂ hr (sub_ne_zero.mp hu)
    rw [show 3 • Affine.Point.some r s hr = _ from succ_nsmul _ 2,h₂',h₃',pointModel]
    refine (frame_spec W.a₄ W.a₆ r s m a (shortPoint_equation W r s hr) hm ha hs hD).trans ?_
    have hl : (v-s)/(u-r) = -(a+m) := by
      apply (div_eq_iff hu).mpr
      unfold v u
      linear_combination -ha
    rw [hl]
    congr 1
    · unfold u; ring
    · unfold v u
      linear_combination -ha
  · funext i
    fin_cases i <;> rfl

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem coord_injective (P Q : W.toAffine.Point) (c : F)
    (he : coord W P = c • coord W Q) : P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some u v h =>
      have hz : (0:F) = c * 1 := congrFun he 2
      have ho : (1:F) = c * v := congrFun he 1
      rw [mul_one] at hz
      exact False.elim (one_ne_zero (by rw [ho,←hz,zero_mul]))
  | some x y h =>
    cases Q with
    | zero =>
      have hz : (1:F) = c * 0 := congrFun he 2
      exact False.elim (one_ne_zero (by rw [hz,mul_zero]))
    | some u v h' =>
      have hc : (1:F) = c * 1 := congrFun he 2
      rw [mul_one] at hc
      rw [←hc,one_smul] at he
      exact (Affine.Point.some.injEq ..).mpr ⟨congrFun he 0,congrFun he 1⟩

/-- If two frames for the same cubic are marked at P and Q, their
projective ratio is the translation Q ↦ P, represented by rho(Q-P). -/
theorem frame_diff (P Q : W.toAffine.Point) (hP hQ : GL (Fin 3) F)
    (he : op (ProjGenLinGroup.mk hP) • sectionModel W.a₄ W.a₆ =
      op (ProjGenLinGroup.mk hQ) • sectionModel W.a₄ W.a₆)
    (hp : (fun i => hP.val i 0) = coord W P)
    (hq : (fun i => hQ.val i 0) = coord W Q)
    (ht : 3 • Q = 3 • P) :
    ProjGenLinGroup.mk hP * (ProjGenLinGroup.mk hQ)⁻¹ =
      rho W ⟨Q-P,by rw [nsmul_sub,ht,sub_self]⟩ := by
  let g := hP*hQ⁻¹
  let s : Stabilizer W := ⟨op (ProjGenLinGroup.mk g),by
    rw [mem_stabilizer_iff,show g = _ from rfl,map_mul,map_inv,op_mul,op_inv,mul_smul,he,
      inv_smul_smul]⟩
  let T := (torsionEquiv W).symm s
  have hT : ProjGenLinGroup.mk g = rho W T :=
    congrArg (fun u => u.val.unop) ((torsionEquiv W).apply_symm_apply s).symm
  obtain ⟨c,_,hc⟩ := rho_translation W T g hT Q
  have hmap : g.val *ᵥ coord W Q = coord W P := by
    rw [←hp,←hq]
    funext i
    change (g.val * hQ.val) i 0 = hP.val i 0
    rw [←Units.val_mul,show g = _ from rfl,inv_mul_cancel_right]
  have hPQ := coord_injective W P (Q-T.val) c (hmap.symm.trans hc)
  rw [←map_inv,←map_mul,hT]
  apply congrArg (rho W)
  exact Subtype.ext (by change T.val = Q-P; rw [hPQ]; abel)

local notation "Ω" => AlgebraicClosure F
local notation "ι" => algebraMap F Ω
local notation "V" => W⁄Ω
local notation "G" => PGL(Fin 3,Ω)

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem pointModel_baseChange (P : W.toAffine.Point) :
    CubicRational.baseChange ι (pointModel W P) = pointModel V (rationalPointMap W P) := by
  cases P with
  | zero =>
    change CubicRational.baseChange ι (sectionModel W.a₄ W.a₆) = sectionModel (ι W.a₄) (ι W.a₆)
    rw [CubicRational.baseChange,sectionModel,coordinates_ofCoordinates]
    congr 1
    funext i
    fin_cases i <;> simp [cubicWeierstrassCoordinates]
  | some x y h =>
    change CubicRational.baseChange ι (slopeModel W.a₄ x y) = slopeModel (ι W.a₄) (ι x) (ι y)
    rw [CubicRational.baseChange,slopeModel,coordinates_ofCoordinates,slopeModel]
    congr 1
    funext i
    fin_cases i <;> simp [map_ofNat]

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem coord_galois (R : GeometricPoints W) (σ : GaloisAut F) :
    (fun i => σ (coord V R i)) = coord V (galoisPointMap W σ R) := by
  cases R with
  | zero =>
    change (fun i => σ (![0,1,0] i)) = ![0,1,0]
    funext i
    fin_cases i <;> simp
  | some x y h =>
    change (fun i => σ (![x,y,1] i)) = ![σ x,σ y,1]
    funext i
    fin_cases i <;> simp

theorem division : DivisionPointInput W 3 := fun P =>
  shortTripling_surjective V (rationalPointMap W P)

open CubicRational (baseChange baseChange_smul gal)

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem canonical_baseChange :
    baseChange ι (sectionModel W.a₄ W.a₆) = sectionModel (V).a₄ (V).a₆ :=
  pointModel_baseChange W 0

/-- The projective transporter g goes from the point model to the section.
The ratio is the Kummer cocycle, with the right-action convention. -/
theorem exists_kummer_transport (P : W.toAffine.Point) :
    ∃ (R : GeometricPoints W) (hR : 3 • R = rationalPointMap W P) (g : G),
      op g • baseChange ι (pointModel W P) = sectionModel (V).a₄ (V).a₆ ∧
      ∀ σ, g⁻¹ * gal σ g = rho V ⟨(kummerCocycle W P R hR).val σ,
        (kummerCocycle W P R hR).torsion σ⟩ := by
  by_cases hp : P = 0
  · subst P
    refine ⟨0,by simp,1,?_,?_⟩
    · rw [op_one,one_smul]
      exact canonical_baseChange W
    intro σ
    rw [inv_one,map_one,mul_one,←rho_zero V]
    apply congrArg (rho V)
    exact Subtype.ext (by change 0 = galoisPointMap W σ 0 - 0; simp)
  obtain ⟨R,hR⟩ := division W P
  have hn : 3 • R ≠ 0 := by
    rw [hR,←map_zero (rationalPointMap W)]
    exact (rationalPointMap_injective W).ne hp
  obtain ⟨h,hh,hc⟩ : ∃ h : GL (Fin 3) Ω, (sectionModel (V).a₄ (V).a₆).transform h.val =
      pointModel V (3 • R) ∧ (fun i => h.val i 0) = coord V R := by
    cases R with
    | zero => exact False.elim (hn (nsmul_zero _))
    | some r s hr => exact frame_of_third V r s hr hn
  have he : op (ProjGenLinGroup.mk h) • sectionModel (V).a₄ (V).a₆ =
      baseChange ι (pointModel W P) := by
    rw [cubicProjective_smul_mk,hh,hR,pointModel_baseChange]
  refine ⟨R,hR,(ProjGenLinGroup.mk h)⁻¹,by rw [op_inv,←he,inv_smul_smul],?_⟩
  intro σ
  let h' := GeneralLinearGroup.map σ.toRingHom h
  have hfix (f : TernaryCubic F) : baseChange σ.toRingHom (baseChange ι f) = baseChange ι f := by
    simp [CubicRational.baseChange,coordinates_ofCoordinates,σ.commutes]
  have he' : op (ProjGenLinGroup.mk h') • sectionModel (V).a₄ (V).a₆ =
      baseChange ι (pointModel W P) := by
    rw [←canonical_baseChange W] at he ⊢
    have hh' := congrArg (baseChange σ.toRingHom) he
    rw [baseChange_smul,hfix,hfix,ProjGenLinGroup.map_mk] at hh'
    exact hh'
  have hc' : (fun i => h'.val i 0) = coord V (galoisPointMap W σ R) := by
    rw [←coord_galois,←hc]
    rfl
  have ht : 3 • galoisPointMap W σ R = 3 • R := by
    rw [←map_nsmul,hR,galoisPointMap_rational]
  rw [inv_inv,map_inv,gal,ProjGenLinGroup.map_mk]
  exact frame_diff V _ _ h h' (he.trans he'.symm) hc hc' ht

/-- Invariants and point condition for the local rational fiber. -/
def Soluble (f : TernaryCubic F) : Prop :=
  ternaryCubic_c4 f.coordinates = -48*W.a₄ ∧ ternaryCubic_c6 f.coordinates = -864*W.a₆ ∧ f.HasPoint

omit [CharZero F] [W.IsElliptic] in
theorem pointModel_soluble (P : W.toAffine.Point) : Soluble W (pointModel W P) := by
  cases P with
  | zero =>
    change Soluble W (sectionModel W.a₄ W.a₆)
    have he : cubicWeierstrassCoordinates W.a₄ W.a₆ =
        fun i => (-1:F)*ternaryCubicWeierstrass W.a₄ W.a₆ i := by
      funext i
      fin_cases i <;> simp [cubicWeierstrassCoordinates,ternaryCubicWeierstrass]
    refine ⟨?_,?_,⟨![0,1,0],fun h => one_ne_zero (congrFun h 1),?_⟩⟩
    · rw [sectionModel,coordinates_ofCoordinates,he,ternaryCubic_c4_scale,ternaryCubic_c4_section]
      ring
    · rw [sectionModel,coordinates_ofCoordinates,he,ternaryCubic_c6_scale,ternaryCubic_c6_section]
      ring
    · change (sectionModel W.a₄ W.a₆).evalAt 0 1 0 = 0
      simp [section_eval,form]
  | some p q h =>
    rw [pointModel]
    obtain ⟨ha,hb⟩ := slopeModel_invariants W.a₄ p q
    refine ⟨ha,?_,⟨![1,0,0],fun he => one_ne_zero (congrFun he 0),?_⟩⟩
    · rw [hb,shortPoint_equation W p q h,shortRhs]
      ring
    · change (slopeModel W.a₄ p q).evalAt 1 0 0 = 0
      simp [slopeModel_eval]

open CubicDescent

def pointTransport (P : W.toAffine.Point) : SectionTransport W (pointModel W P) := by
  apply Classical.choice
  obtain ⟨R,hR,g,hg,_⟩ := exists_kummer_transport W P
  exact ⟨⟨g,hg.trans (canonical_baseChange W).symm⟩⟩

theorem orbitClass_point (P : W.toAffine.Point) (t : SectionTransport W (pointModel W P))
    (d : DivisionPointInput W 3) :
    orbitClass W t = kummerClass W d P := by
  obtain ⟨R,hR,g,hg,hc⟩ := exists_kummer_transport W P
  rw [kummerClass_eq_of_lift W d P R hR]
  exact orbitClass_eq_of_transport W t _ g hg hc

theorem pointModel_equivalent_iff (P Q : W.toAffine.Point) :
    orbitRel (PGL(Fin 3,F))ᵐᵒᵖ (TernaryCubic F) (pointModel W P) (pointModel W Q) ↔
      P-Q ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) 3).range := by
  rw [←orbitClass_eq_iff W (pointTransport W P) (pointTransport W Q),
    orbitClass_point W P _ (division W),orbitClass_point W Q _ (division W)]
  exact ⟨sub_mem_of_kummerClass_eq W _ P Q,kummerClass_eq_of_sub_mem W _ P Q⟩

variable {K : Type} [Field K] [NumberField K] (v₀ : FinitePrime K)
  (hInv : FisherCubicDiscriminantInvariant v₀)

include hInv in
theorem soluble_normalForm {f : TernaryCubic F} (hf : Soluble W f) :
    ∃ P : W.toAffine.Point, orbitRel (PGL(Fin 3,F))ᵐᵒᵖ (TernaryCubic F) (pointModel W P) f := by
  obtain ⟨g,hg,he⟩ := soluble_shortModel v₀ hInv f hf.2.2 _ _ (disc_ne W) hf.1 hf.2.1
  let b := GeneralLinearGroup.mkOfDetNeZero g hg
  rcases he with he|⟨p,q,hpq,he⟩
  · obtain ⟨u,hu⟩ := cubicSection_sign W.a₄ W.a₆
    refine ⟨0,op (ProjGenLinGroup.mk (b*u)),?_⟩
    change op (ProjGenLinGroup.mk (b*u)) • f = _
    rw [cubicProjective_smul_mk,Units.val_mul,←transform_mul,show b.val = g from rfl,he]
    exact hu
  have hn : W.toAffine.Nonsingular p q := by
    apply Affine.equation_iff_nonsingular.mp
    apply (Affine.equation_iff _ _).mpr
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF] using hpq
  exact ⟨Affine.Point.some p q hn,op (ProjGenLinGroup.mk b),
    (cubicProjective_smul_mk b f).trans he⟩

include hInv in
omit [CharZero F] [W.IsElliptic] in
theorem invariants_of_transport {f : TernaryCubic F} (t : SectionTransport W f) :
    ternaryCubic_c4 f.coordinates = -48 * W.a₄ ∧
    ternaryCubic_c6 f.coordinates = -864 * W.a₆ := by
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective t.g
  have he := t.spec
  rw [←hg,cubicProjective_smul_mk] at he
  obtain ⟨ha,hb⟩ := ternaryCubicTransform_c4c6 v₀ hInv (baseChange ι f) g.val g.det_ne_zero
  have hs : Soluble W (sectionModel W.a₄ W.a₆) := pointModel_soluble W 0
  have h4 (u : TernaryCubic F) :
      ternaryCubic_c4 (baseChange ι u).coordinates = ι (ternaryCubic_c4 u.coordinates) := by
    rw [CubicRational.baseChange,coordinates_ofCoordinates,←ternaryCubic_c4_map]
  have h6 (u : TernaryCubic F) :
      ternaryCubic_c6 (baseChange ι u).coordinates = ι (ternaryCubic_c6 u.coordinates) := by
    rw [CubicRational.baseChange,coordinates_ofCoordinates,←ternaryCubic_c6_map]
  rw [he,h4,h4,hs.1] at ha
  rw [he,h6,h6,hs.2.1] at hb
  exact ⟨(ι).injective ha.symm,(ι).injective hb.symm⟩

theorem hasPoint_of_orbitClass_mem {f : TernaryCubic F} (t : SectionTransport W f)
    (d : DivisionPointInput W 3) (hm : orbitClass W t ∈ Set.range (kummerClass W d)) :
    f.HasPoint := by
  obtain ⟨P,hP⟩ := hm
  obtain ⟨q,hq⟩ := (orbitClass_eq_iff W (pointTransport W P) t).mp
    ((orbitClass_point W P _ d).trans hP)
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective q.unop
  change op q.unop • f = _ at hq
  rw [←hg,cubicProjective_smul_mk] at hq
  rw [←hasPoint_transform_iff f g.val g.det_ne_zero,hq]
  exact (pointModel_soluble W P).2.2

include hInv in
/-- The soluble orbit criterion, for an arbitrary characteristic zero
base field.  The invariants are recovered from the transporter. -/
theorem orbitClass_mem_iff {f : TernaryCubic F} (t : SectionTransport W f)
    (d : DivisionPointInput W 3) :
    orbitClass W t ∈ Set.range (kummerClass W d) ↔ f.HasPoint := by
  refine ⟨hasPoint_of_orbitClass_mem W t d,?_⟩
  intro hp
  obtain ⟨ha,hb⟩ := invariants_of_transport W v₀ hInv t
  obtain ⟨P,hP⟩ := soluble_normalForm W v₀ hInv (f:=f) ⟨ha,hb,hp⟩
  exact ⟨P,(orbitClass_point W P (pointTransport W P) d).symm.trans
    ((orbitClass_eq_iff W _ t).mpr hP)⟩

abbrev SolubleFiber := {f : TernaryCubic F // Soluble W f}
abbrev SolubleOrbit := OrbitQuotient (Soluble W)

def pointOrbit (P : W.toAffine.Point) : SolubleOrbit W :=
  Quotient.mk _ (⟨pointModel W P,pointModel_soluble W P⟩ : SolubleFiber W)

theorem pointOrbit_eq_iff (P Q : W.toAffine.Point) :
    pointOrbit W P = pointOrbit W Q ↔
      P-Q ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) 3).range := by
  rw [←pointModel_equivalent_iff]
  refine ⟨?_,fun h => Quotient.sound h⟩
  intro h
  have he := Quotient.exact h
  exact he

def quotientToOrbit : DivisionQuotient W.toAffine.Point 3 → SolubleOrbit W :=
  Quotient.lift (pointOrbit W) fun P Q h =>
    (pointOrbit_eq_iff W P Q).mpr (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h))

include hInv in
theorem quotientToOrbit_bijective : Function.Bijective (quotientToOrbit W) := by
  constructor
  · intro P Q
    induction P using QuotientAddGroup.induction_on with
    | _ P =>
      induction Q using QuotientAddGroup.induction_on with
      | _ Q =>
        intro h
        exact QuotientAddGroup.eq_iff_sub_mem.mpr ((pointOrbit_eq_iff W P Q).mp h)
  · intro o
    induction o using Quotient.inductionOn with
    | _ f =>
      obtain ⟨P,hP⟩ := soluble_normalForm W v₀ hInv f.property
      exact ⟨QuotientAddGroup.mk P,Quotient.sound hP⟩

/-- H, local-orbits, m=3. The field need not be complete. -/
def solubleOrbitEquiv : SolubleOrbit W ≃ DivisionQuotient W.toAffine.Point 3 :=
  (Equiv.ofBijective (quotientToOrbit W) (quotientToOrbit_bijective W v₀ hInv)).symm

theorem solubleOrbitEquiv_point (P : W.toAffine.Point) :
    solubleOrbitEquiv W v₀ hInv (pointOrbit W P) = QuotientAddGroup.mk P :=
  (solubleOrbitEquiv W v₀ hInv).apply_symm_apply (QuotientAddGroup.mk P)

include hInv in
theorem solubleStabilizer_card (f : SolubleFiber W) :
    Nat.card (stabilizer (PGL(Fin 3,F))ᵐᵒᵖ f.val) = Nat.card (Torsion W) :=
  rationalStabilizer_card W (transport_of_invariants W v₀ hInv f.val f.property.1 f.property.2.1).some

/-- The quotient bijection intertwines the canonical orbit embedding with
the genuine Kummer map, including its sign. -/
theorem orbitClass_quotient (f : SolubleFiber W) (t : SectionTransport W f.val)
    (d : DivisionPointInput W 3) :
    orbitClass W t = kummerQuotient W d (solubleOrbitEquiv W v₀ hInv (Quotient.mk _ f)) := by
  obtain ⟨P,hP⟩ := soluble_normalForm W v₀ hInv f.property
  have he : pointOrbit W P = Quotient.mk _ f := Quotient.sound hP
  rw [←he,solubleOrbitEquiv_point]
  exact ((orbitClass_eq_iff W (pointTransport W P) t).mpr hP).symm.trans
    (orbitClass_point W P _ d)

open scoped BigOperators ENNReal

include hInv in
theorem solubleOrbit_mass [Finite (DivisionQuotient W.toAffine.Point 3)] :
    (∑ᶠ o : SolubleOrbit W, (1:ℝ)/Nat.card (stabilizer (PGL(Fin 3,F))ᵐᵒᵖ o.out.val)) =
      (Nat.card (DivisionQuotient W.toAffine.Point 3):ℝ)/Nat.card (Torsion W) := by
  let e := solubleOrbitEquiv W v₀ hInv
  let : Finite (SolubleOrbit W) := Finite.of_equiv _ e.symm
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [solubleStabilizer_card W v₀ hInv]
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,
    Nat.card_congr e,nsmul_eq_mul]
  ring

section FinitePlace
variable (v : FinitePrime K)
local instance localCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

/-- The reciprocal stabilizer mass includes the factor at primes above 3. -/
theorem solubleOrbit_mass_finitePlace (hI : FisherCubicDiscriminantInvariant v) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsShortNF] [E.IsElliptic] :
    Finite (SolubleOrbit E) ∧
      (∑ᶠ o : SolubleOrbit E,
        (1:ℝ)/Nat.card (stabilizer (PGL(Fin 3,LocalField v))ᵐᵒᵖ o.out.val)) =
        primeNorm v ^ localNatOrder v 3 := by
  obtain ⟨hfin,hc⟩ := mattuck_division_card v hM E 3 (by decide)
  have ht : Nat.card (Torsion E) ≠ 0 := left_ne_zero_of_mul (hc.symm.trans_ne Nat.card_pos.ne')
  refine ⟨Finite.of_equiv _ (solubleOrbitEquiv E v hI).symm,?_⟩
  rw [solubleOrbit_mass E v hI,hc,Nat.cast_mul,Nat.cast_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht)]
  rfl

theorem solubleOrbit_mass_finitePlace_ennreal
    (hI : FisherCubicDiscriminantInvariant v) (hM : MattuckInput K)
    (E : WeierstrassCurve (LocalField v)) [E.IsShortNF] [E.IsElliptic] :
    (∑' o : SolubleOrbit E,
      (Nat.card (stabilizer (PGL(Fin 3,LocalField v))ᵐᵒᵖ o.out.val):ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (primeNorm v ^ localNatOrder v 3) := by
  obtain ⟨hfin,h⟩ := solubleOrbit_mass_finitePlace v hI hM E
  let : Fintype (SolubleOrbit E) := Fintype.ofFinite _
  rw [←h,finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_congr rfl
  intro o _
  have hp : (0:ℝ) < Nat.card (Torsion E) := by
    obtain ⟨_,hc⟩ := mattuck_division_card v hM E 3 (by decide)
    have ht : Nat.card (Torsion E) ≠ 0 := left_ne_zero_of_mul (hc.symm.trans_ne Nat.card_pos.ne')
    exact_mod_cast Nat.pos_of_ne_zero ht
  rw [solubleStabilizer_card E v hI,ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_one,
    ENNReal.ofReal_natCast,one_div]

end FinitePlace

/-- The rational section is the unique orbit of cohomology class zero.
The sign matrix reconciles the two section conventions. -/
theorem orbitClass_zero_section (t : SectionTransport W (pointModel W 0)) :
    orbitClass W t = 0 := by
  have h0 : 3 • (0 : GeometricPoints W) = rationalPointMap W 0 := by simp
  rw [orbitClass_point W 0 t (division W),kummerClass_eq_of_lift W (division W) 0 0 h0]
  exact cocycleClass_zero (W:=W) (m:=3)

include hInv in
theorem orbitClass_zero_iff {f : TernaryCubic F} (t : SectionTransport W f) :
    orbitClass W t = 0 ↔ f.SectionEquivalent := by
  obtain ⟨s,hs⟩ := cubicSection_sign W.a₄ W.a₆
  have hz := orbitClass_zero_section W (pointTransport W 0)
  rw [eq_comm,←hz,orbitClass_eq_iff]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective q.unop
    change op q.unop • f = ofCoordinates (cubicWeierstrassCoordinates W.a₄ W.a₆) at hq
    rw [←hg,cubicProjective_smul_mk] at hq
    refine ⟨g*s⁻¹,W.a₄,W.a₆,?_⟩
    rw [Units.val_mul,←transform_mul,hq,←hs,transform_mul,←Units.val_mul,
      mul_inv_cancel,Units.val_one,transform_one]
  · rintro ⟨g,A,B,hg⟩
    obtain ⟨ha,hb⟩ := invariants_of_transport W v₀ hInv t
    obtain ⟨h4,h6⟩ := ternaryCubicTransform_c4c6 v₀ hInv f g.val g.det_ne_zero
    rw [hg,coordinates_ofCoordinates,ternaryCubic_c4_section,ha] at h4
    rw [hg,coordinates_ofCoordinates,ternaryCubic_c6_section,hb] at h6
    have hA : A = W.a₄ := mul_left_cancel₀ (by norm_num : (-48:F) ≠ 0) h4
    have hB : B = W.a₆ := mul_left_cancel₀ (by norm_num : (-864:F) ≠ 0) h6
    subst A B
    refine ⟨op (ProjGenLinGroup.mk (g*s)),?_⟩
    change op (ProjGenLinGroup.mk (g*s)) • f = _
    rw [cubicProjective_smul_mk,Units.val_mul,←transform_mul,hg]
    exact hs

end SelmerRank.CubicKummer
