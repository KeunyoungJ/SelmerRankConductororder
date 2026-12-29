import SelmerRank.CubicArchStabilizerCard
import SelmerRank.CubicRational
import SelmerRank.ShortTripling
import SelmerRank.ProjectiveLinearDescent
import SelmerRank.QuarticHalfNaturality
import SelmerRank.DivisionCard

/-! The determinant-normalized stabilizer of the short cubic section
is the group of three-torsion points, compatibly with base change.
The matrix for P takes P to infinity and infinity to -P. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

noncomputable section
open Matrix MulOpposite MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.CubicFlex

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
  [W.IsShortNF] [W.IsElliptic]

abbrev Torsion := {P : W.toAffine.Point // 3 • P = 0}
abbrev Stabilizer := Stab W.a₄ W.a₆

omit [CharZero F] in
theorem disc_ne : 4*W.a₄^3+27*W.a₆^2 ≠ 0 := by
  have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
  rw [Δ_of_isShortNF] at h
  exact (mul_ne_zero_iff.mp h).2

theorem torsion_iff (x y : F) (h : W.toAffine.Nonsingular x y) :
    3 • Affine.Point.some x y h = 0 ↔ psi W.a₄ W.a₆ x = 0 := by
  rw [shortPoint_triple_zero_iff W,psi_eq]
  rfl

def flexOfTorsion : Torsion W → Option (Flex W.a₄ W.a₆)
  | ⟨.zero,_⟩ => none
  | ⟨.some x y h,ht⟩ =>
    some ⟨(x,y),(torsion_iff W x y h).mp ht,shortPoint_equation W x y h⟩

theorem flexOfTorsion_bijective : Function.Bijective (flexOfTorsion W) := by
  constructor
  · rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
    cases P <;> cases Q <;> simp [flexOfTorsion,Subtype.ext_iff] at he ⊢
    exact he
  · rintro (_|⟨⟨x,y⟩,hx,hy⟩)
    · exact ⟨⟨0,by simp⟩,rfl⟩
    have he : W.toAffine.Equation x y := by
      apply (Affine.equation_iff _ _).mpr
      simpa [rhs] using hy
    have h := Affine.equation_iff_nonsingular.mp he
    exact ⟨⟨.some x y h,(torsion_iff W x y h).mpr hx⟩,rfl⟩

def torsionEquiv : Torsion W ≃ Stabilizer W :=
  (Equiv.ofBijective _ (flexOfTorsion_bijective W)).trans (equiv _ _ (disc_ne W))

def rho (P : Torsion W) : PGL(Fin 3,F) := (torsionEquiv W P).val.unop

theorem rho_zero : rho W ⟨0,by simp⟩ = 1 := rfl

theorem rho_some (x y : F) (h : W.toAffine.Nonsingular x y)
    (ht : 3 • Affine.Point.some x y h = 0) :
    rho W ⟨.some x y h,ht⟩ = ProjGenLinGroup.mk
      (lift _ _ (disc_ne W) ⟨(x,y),(torsion_iff W x y h).mp ht,shortPoint_equation W x y h⟩) := rfl

theorem rho_stabilizes (P : Torsion W) :
    op (rho W P) • sectionModel W.a₄ W.a₆ = sectionModel W.a₄ W.a₆ :=
  (torsionEquiv W P).property

theorem rho_injective : Function.Injective (rho W) := by
  intro P Q h
  exact (torsionEquiv W).injective (Subtype.ext (unop_injective h))

theorem section_stabilizer_card :
    Nat.card (Stabilizer W) = Nat.card (Torsion W) := Nat.card_congr (torsionEquiv W).symm


/-- In the stabilizer, the second column determines the projective matrix.
The finite column (x,-y,1) corresponds to translation by the negative of (x,y). -/
theorem rho_of_column (g : GL (Fin 3) F)
    (hg : (sectionModel W.a₄ W.a₆).transform g.val = sectionModel W.a₄ W.a₆)
    (x y : F) (h : W.toAffine.Nonsingular x y) (ht : 3 • Affine.Point.some x y h = 0)
    (hx : g.val 0 1 = x * g.val 2 1) (hy : g.val 1 1 = -y * g.val 2 1) :
    rho W ⟨.some x y h,ht⟩ = ProjGenLinGroup.mk g := by
  let s : Stabilizer W := ⟨op (ProjGenLinGroup.mk g),by
    rw [mem_stabilizer_iff,cubicProjective_smul_mk]
    exact hg⟩
  obtain ⟨⟨P,hP⟩,he⟩ := (torsionEquiv W).surjective s
  have he' : rho W ⟨P,hP⟩ = ProjGenLinGroup.mk g := congrArg (fun a => a.val.unop) he
  cases P with
  | zero =>
    have h0 : ProjGenLinGroup.mk g = ProjGenLinGroup.mk (1 : GL (Fin 3) F) :=
      he'.symm.trans (map_one _).symm
    obtain ⟨u,hu⟩ := scalar_entries _ _ h0
    have ha : u * g.val 2 1 = 0 := by simpa using hu 2 1
    have hb : u * g.val 1 1 = 1 := by simpa using hu 1 1
    exact False.elim (one_ne_zero (by linear_combination -hb + u*hy - y*ha))
  | some a b h' =>
    have h0 := he'.symm
    rw [rho_some] at h0
    obtain ⟨u,hu⟩ := scalar_entries _ _ h0
    have ha : u * g.val 0 1 = a := hu 0 1
    have hb : u * g.val 1 1 = -b := hu 1 1
    have hc : u * g.val 2 1 = 1 := hu 2 1
    have hax : a = x := by linear_combination -ha + u*hx + x*hc
    have hby : b = y := by linear_combination hb - u*hy + y*hc
    subst hax hby
    exact he'

omit [CharZero F] in
/-- Secant computation for the image of the negative of a point.
Only the second point needs to be a flex. -/
theorem trans_secant (A B x y u v m k : F) (hx : x ≠ u)
    (hp : y^2 = rhs A B x) (hq : v^2 = rhs A B u)
    (hm : 2*v*m = 3*u^2+A) (hs : m^2 = 3*u) (hk : k*(x-u) = y-v) :
    let X := k^2-x-u
    let Y := k*(x-X)-y
    let Z := -m*x-y+(m*u-v)
    (2*v-u*m)*x+u*(-y)+u*(m*u-3*v) = X*Z ∧
    (-v*m)*x+(-v)*(-y)+v*(m*u-3*v) = -Y*Z := by
  dsimp only
  have he : (x-u)*(k^2-x-2*u) = -2*v*(k-m) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    unfold rhs at hp hq
    linear_combination hp - hq + (k*(x-u)+y+v)*hk - (x-u)*hm
  have hX : 2*v*(x-u) = (k^2-x-2*u)*(-m*x-y+(m*u-v)) := by
    linear_combination (k+m)*he - (k^2-x-2*u)*hk + 2*v*hs
  constructor
  · linear_combination hX
  · linear_combination k*hX + (-m*(x-u)-y-3*v)*hk

theorem rho_add_of_column (x y u v X Y : F)
    (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular u v)
    (hR : W.toAffine.Nonsingular X Y)
    (hp : 3 • Affine.Point.some x y h = 0) (hq : 3 • Affine.Point.some u v h' = 0)
    (hsum : Affine.Point.some x y h + Affine.Point.some u v h' = Affine.Point.some X Y hR)
    (hc : let m := sl W.a₄ u v
          let Z := -m*x-y+(m*u-v)
          (2*v-u*m)*x+u*(-y)+u*(m*u-3*v) = X*Z ∧
          (-v*m)*x+(-v)*(-y)+v*(m*u-3*v) = -Y*Z) :
    rho W ⟨Affine.Point.some x y h + Affine.Point.some u v h',
      by rw [nsmul_add,hp,hq,add_zero]⟩ =
      rho W ⟨.some u v h',hq⟩ * rho W ⟨.some x y h,hp⟩ := by
  let P : Flex W.a₄ W.a₆ := ⟨(x,y),(torsion_iff W x y h).mp hp,shortPoint_equation W x y h⟩
  let Q : Flex W.a₄ W.a₆ := ⟨(u,v),(torsion_iff W u v h').mp hq,shortPoint_equation W u v h'⟩
  let g := lift _ _ (disc_ne W) Q * lift _ _ (disc_ne W) P
  have hg : (sectionModel W.a₄ W.a₆).transform g.val = sectionModel W.a₄ W.a₆ := by
    rw [show g = _ from rfl,Units.val_mul,←TernaryCubic.transform_mul,lift_preserves,lift_preserves]
  have ht : 3 • Affine.Point.some X Y hR = 0 := by rw [←hsum,nsmul_add,hp,hq,add_zero]
  have he : (⟨Affine.Point.some x y h + Affine.Point.some u v h',by rw [nsmul_add,hp,hq,add_zero]⟩ : Torsion W) =
      ⟨Affine.Point.some X Y hR,ht⟩ := Subtype.ext hsum
  rw [he,rho_some W u,rho_some W x,←map_mul]
  apply rho_of_column W g hg
  · change ((trans u v (sl W.a₄ u v)) * (trans x y (sl W.a₄ x y))) 0 1 = X *
      ((trans u v (sl W.a₄ u v)) * (trans x y (sl W.a₄ x y))) 2 1
    simpa [Matrix.mul_apply,Fin.sum_univ_three,trans,sub_eq_add_neg] using hc.1
  · change ((trans u v (sl W.a₄ u v)) * (trans x y (sl W.a₄ x y))) 1 1 = -Y *
      ((trans u v (sl W.a₄ u v)) * (trans x y (sl W.a₄ x y))) 2 1
    simpa [Matrix.mul_apply,Fin.sum_univ_three,trans,sub_eq_add_neg] using hc.2

theorem rho_add_rev (P Q : Torsion W) :
    rho W ⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩ = rho W Q * rho W P := by
  rcases P with ⟨P,hp⟩
  rcases Q with ⟨Q,hq⟩
  cases P with
  | zero =>
    rw [show rho W ⟨.zero,hp⟩ = 1 from rfl,mul_one]
    exact congrArg (rho W) (Subtype.ext (zero_add Q))
  | some x y h =>
    cases Q with
    | zero =>
      rw [show rho W ⟨.zero,hq⟩ = 1 from rfl,one_mul]
      exact congrArg (rho W) (Subtype.ext (add_zero _))
    | some u v h' =>
      by_cases hx : x = u
      · subst u
        rcases Affine.Y_eq_of_X_eq h.1 h'.1 rfl with hy | hy
        · subst v
          have hd : Affine.Point.some x y h + Affine.Point.some x y h = -Affine.Point.some x y h := by
            apply eq_neg_of_add_eq_zero_left
            rw [←two_nsmul,←succ_nsmul]
            exact hp
          rw [Affine.Point.neg_some] at hd
          apply rho_add_of_column W _ _ _ _ _ _ h h' _ hp hq hd
          rw [shortPoint_negY]
          constructor <;> ring
        · have ha : Affine.Point.some x y h + Affine.Point.some x v h' = 0 :=
            Affine.Point.add_of_Y_eq rfl hy
          have he : (⟨Affine.Point.some x y h + Affine.Point.some x v h',
              by rw [nsmul_add,hp,hq,add_zero]⟩ : Torsion W) = ⟨0,by simp⟩ := Subtype.ext ha
          dsimp only
          rw [he,rho_zero,rho_some,rho_some,←map_mul]
          symm
          apply fixes_infinity W.a₄ W.a₆
          · rw [Units.val_mul,←TernaryCubic.transform_mul,lift_preserves,lift_preserves]
          · rw [shortPoint_negY] at hy
            change ((trans x v (sl W.a₄ x v)) * (trans x y (sl W.a₄ x y))) 2 1 = 0
            simp [Matrix.mul_apply,Fin.sum_univ_three,trans,hy]
      obtain ⟨_,hm,hs⟩ := slope _ _ u v (disc_ne W) ((torsion_iff W u v h').mp hq)
        (shortPoint_equation W u v h')
      obtain ⟨hR,hadd⟩ := shortPoint_add_formula W x y u v h h' hx
      apply rho_add_of_column W _ _ _ _ _ _ h h' hR hp hq hadd
      exact trans_secant _ _ x y u v _ _ hx (shortPoint_equation W x y h)
        (shortPoint_equation W u v h') hm hs (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))

theorem rho_add (P Q : Torsion W) :
    rho W ⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩ = rho W P * rho W Q := by
  rw [←rho_add_rev]
  exact congrArg (rho W) (Subtype.ext (add_comm _ _))

theorem equiv_mul (s t : Stabilizer W) :
    ((torsionEquiv W).symm (s*t)).val =
      ((torsionEquiv W).symm s).val + ((torsionEquiv W).symm t).val := by
  let P := (torsionEquiv W).symm s
  let Q := (torsionEquiv W).symm t
  let R : Torsion W := ⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩
  have he : torsionEquiv W R = s*t := by
    apply Subtype.ext
    apply unop_injective
    change rho W R = t.val.unop * s.val.unop
    rw [show rho W R = rho W Q * rho W P from rho_add_rev W P Q]
    simp only [rho,P,Q,Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((torsionEquiv W).symm_apply_eq.mpr he.symm)

theorem stab_comm (s t : Stabilizer W) : s*t = t*s := by
  apply (torsionEquiv W).symm.injective
  exact Subtype.ext (by rw [equiv_mul,equiv_mul,add_comm])

/-- A group isomorphism with the kernel of multiplication by three. -/
def stabilizerAddEquiv :
    Additive (Stabilizer W) ≃+ killedSubgroup W.toAffine.Point 3 where
  toFun s := (torsionEquiv W).symm s.toMul
  invFun P := Additive.ofMul (torsionEquiv W P)
  left_inv s := congrArg Additive.ofMul ((torsionEquiv W).apply_symm_apply s.toMul)
  right_inv P := (torsionEquiv W).symm_apply_apply P
  map_add' s t := Subtype.ext (equiv_mul W s.toMul t.toMul)

section Naturality
variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [CharZero L] [CharZero M]
  (V : WeierstrassCurve K) [V.IsShortNF] [V.IsElliptic]

theorem rho_map (φ : L →ₐ[K] M) (P : Torsion (V⁄L)) :
    ProjGenLinGroup.map φ.toRingHom (rho (V⁄L) P) =
      rho (V⁄M) ⟨Affine.Point.map (W' := V) φ P.val,
        by rw [←map_nsmul,P.property,map_zero]⟩ := by
  rcases P with ⟨P,hP⟩
  cases P with
  | zero => exact map_one _
  | some x y h =>
    dsimp only
    rw [rho_some,ProjGenLinGroup.map_mk]
    have hn := (V.toAffine.baseChange_nonsingular φ.injective x y).mpr h
    have ht : 3 • Affine.Point.some (φ x) (φ y) hn = 0 := by
      change 3 • Affine.Point.map (W' := V) φ (Affine.Point.some x y h) = 0
      rw [←map_nsmul,hP,map_zero]
    refine Eq.trans ?_ (rho_some (V⁄M) (φ x) (φ y) hn ht).symm
    congr 1
    apply Units.ext
    change (trans x y (sl (V⁄L).a₄ x y)).map φ.toRingHom =
      trans (φ x) (φ y) (sl (V⁄M).a₄ (φ x) (φ y))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trans,sl,map_div₀,map_ofNat]

end Naturality

local notation "Ω" => AlgebraicClosure F
local notation "V" => W⁄Ω
local notation "S" => Stabilizer V
local notation "ι" => algebraMap F Ω

def geometricEquiv : S ≃ GeometricTorsion W 3 := (torsionEquiv V).symm

theorem geometricEquiv_mul (s t : S) :
    (geometricEquiv W (s*t)).val = (geometricEquiv W s).val + (geometricEquiv W t).val :=
  equiv_mul V s t

theorem rho_geometricEquiv (s : S) : rho V (geometricEquiv W s) = s.val.unop :=
  congrArg (fun a => a.val.unop) ((torsionEquiv V).apply_symm_apply s)

theorem rho_galois (σ : GaloisAut F) (P : GeometricTorsion W 3) :
    CubicRational.gal σ (rho V P) =
      rho V ⟨galoisPointMap W σ P.val,by rw [←map_nsmul,P.property,map_zero]⟩ :=
  rho_map W σ.toAlgHom P

def geometricGalois (σ : GaloisAut F) (s : S) : S :=
  ⟨op (CubicRational.gal σ s.val.unop),by
    rw [mem_stabilizer_iff,←rho_geometricEquiv W s,rho_galois]
    exact rho_stabilizes V _⟩

theorem geometricEquiv_galois (σ : GaloisAut F) (s : S) :
    (geometricEquiv W (geometricGalois W σ s)).val =
      galoisPointMap W σ (geometricEquiv W s).val := by
  let P : GeometricTorsion W 3 := ⟨galoisPointMap W σ (geometricEquiv W s).val,
    by rw [←map_nsmul,(geometricEquiv W s).property,map_zero]⟩
  have he : geometricEquiv W (geometricGalois W σ s) = P := by
    apply rho_injective V
    rw [rho_geometricEquiv]
    exact (rho_galois W σ (geometricEquiv W s) |>.symm.trans
      (by rw [rho_geometricEquiv]; rfl)).symm
  exact congrArg Subtype.val he

theorem geometricEquiv_fixed (s : S) :
    projectiveLinearFixed s.val.unop ↔
      (geometricEquiv W s).val ∈ Set.range (rationalPointMap W) := by
  rw [rationalPointMap_range_iff_fixed]
  apply forall_congr'
  intro σ
  rw [←geometricEquiv_galois,Subtype.val_inj,(geometricEquiv W).injective.eq_iff,
    ←Subtype.val_inj,←unop_injective.eq_iff]
  rfl

theorem rho_rational (P : Torsion W) :
    ProjGenLinGroup.map ι (rho W P) =
      rho V ⟨rationalPointMap W P.val,by rw [←map_nsmul,P.property,map_zero]⟩ :=
  rho_map W (Algebra.ofId F Ω) P


def coord : W.toAffine.Point → Fin 3 → F
  | .zero => ![0,1,0]
  | .some x y _ => ![x,y,1]

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem coord_ne_zero (P : W.toAffine.Point) : coord W P ≠ 0 := by
  intro he
  cases P with
  | zero => exact one_ne_zero (congrFun he 1)
  | some x y h => exact one_ne_zero (congrFun he 2)

omit [CharZero F] [W.IsElliptic] in
theorem coord_neg_some (x y : F) (h : W.toAffine.Nonsingular x y) :
    coord W (-Affine.Point.some x y h) = ![x,-y,1] := by
  rw [Affine.Point.neg_some,coord,shortPoint_negY]

theorem trans_translation (u v : F) (h' : W.toAffine.Nonsingular u v)
    (hq : 3 • Affine.Point.some u v h' = 0) (P : W.toAffine.Point) :
    ∃ c : F, trans u v (sl W.a₄ u v) *ᵥ coord W (-P) =
      c • coord W (-(P + Affine.Point.some u v h')) := by
  let m := sl W.a₄ u v
  cases P with
  | zero =>
    refine ⟨1,?_⟩
    rw [show Affine.Point.zero = (0 : W.toAffine.Point) from rfl,zero_add,neg_zero,
      coord_neg_some,one_smul]
    funext i
    fin_cases i <;> simp [trans,coord,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  | some x y h =>
    rw [coord_neg_some]
    by_cases hx : x = u
    · subst u
      rcases Affine.Y_eq_of_X_eq h.1 h'.1 rfl with hy | hy
      · subst v
        have hd : Affine.Point.some x y h + Affine.Point.some x y h' = -Affine.Point.some x y h := by
          apply eq_neg_of_add_eq_zero_left
          rw [←two_nsmul,←succ_nsmul]
          exact hq
        refine ⟨-2*y,?_⟩
        rw [hd,neg_neg,coord]
        funext i
        fin_cases i <;> simp [trans,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
      · refine ⟨-4*v^2,?_⟩
        rw [Affine.Point.add_of_Y_eq rfl hy,neg_zero]
        rw [shortPoint_negY] at hy
        funext i
        fin_cases i <;> simp [trans,coord,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hy] <;> ring
    obtain ⟨_,hm,hs⟩ := slope _ _ u v (disc_ne W) ((torsion_iff W u v h').mp hq)
      (shortPoint_equation W u v h')
    obtain ⟨hR,hadd⟩ := shortPoint_add_formula W x y u v h h' hx
    obtain ⟨hX,hY⟩ := trans_secant _ _ x y u v _ _ hx (shortPoint_equation W x y h)
      (shortPoint_equation W u v h') hm hs (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
    refine ⟨-m*x-y+(m*u-v),?_⟩
    rw [hadd,coord_neg_some]
    funext i
    fin_cases i
    · simpa [m,trans,Matrix.mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg,mul_comm] using hX
    · simpa [m,trans,Matrix.mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg,mul_comm] using hY
    · simp [m,trans,Matrix.mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]


/-- Every GL representative acts on all points by R ↦ R - T. -/
theorem rho_translation (T : Torsion W) (g : GL (Fin 3) F)
    (hg : ProjGenLinGroup.mk g = rho W T) (R : W.toAffine.Point) :
    ∃ c : F, c ≠ 0 ∧ g.val *ᵥ coord W R = c • coord W (R - T.val) := by
  obtain ⟨H,hH,c,hc⟩ : ∃ H : GL (Fin 3) F, ProjGenLinGroup.mk H = ProjGenLinGroup.mk g ∧
      ∃ c : F, H.val *ᵥ coord W R = c • coord W (R - T.val) := by
    rw [hg]
    rcases T with ⟨T,hT⟩
    cases T with
    | zero =>
      refine ⟨1,map_one _,1,?_⟩
      change (1 : Matrix (Fin 3) (Fin 3) F) *ᵥ coord W R = (1 : F) • coord W (R-0)
      rw [sub_zero,one_mulVec,one_smul]
    | some x y h =>
      rw [rho_some]
      refine ⟨_,rfl,?_⟩
      obtain ⟨c,hc⟩ := trans_translation W x y h hT (-R)
      rw [neg_neg,show -(-R+Affine.Point.some x y h) = R-Affine.Point.some x y h by abel] at hc
      exact ⟨c,hc⟩
  obtain ⟨u,hu⟩ := scalar_entries _ _ hH
  have hg' : g.val = u • H.val := Matrix.ext fun i j => (hu i j).symm
  have he : g.val *ᵥ coord W R = (u*c) • coord W (R - T.val) := by
    rw [hg',Matrix.smul_mulVec,hc,smul_smul]
  refine ⟨u*c,?_,he⟩
  intro hz
  rw [hz,zero_smul] at he
  apply coord_ne_zero W R
  have h := congrArg (fun v => g⁻¹.val *ᵥ v) he
  simpa [Matrix.mulVec_mulVec,←Units.val_mul] using h

end SelmerRank.CubicFlex

