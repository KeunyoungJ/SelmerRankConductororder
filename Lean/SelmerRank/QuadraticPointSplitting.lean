import SelmerRank.QuadraticExtension
import SelmerRank.CoordinateChange

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

section Involution

variable {G : Type} [AddCommGroup G] (s : G →+ G)

def fixedPoints : AddSubgroup G where
  carrier := {x | s x = x}
  zero_mem' := map_zero _
  add_mem' := fun hx hy => by
    change s (_+_) = _
    rw [map_add,hx,hy]
  neg_mem' := fun hx => by change s (-_) = _; rw [map_neg,hx]

def antiFixedPoints : AddSubgroup G where
  carrier := {x | s x = -x}
  zero_mem' := by simp
  add_mem' := fun hx hy => by
    change s (_+_) = -(_+_)
    rw [map_add,hx,hy,neg_add]
  neg_mem' := fun hx => by change s (-_) = _; rw [map_neg,hx]

def plusMinusSum : fixedPoints s × antiFixedPoints s →+ G where
  toFun x := x.1.val+x.2.val
  map_zero' := by simp
  map_add' := by intro x y; change _+_+(_+_)=_+_+(_+_); abel

variable (hs : ∀ x : G, s (s x) = x)

def plusMinusTrace : G →+ fixedPoints s × antiFixedPoints s where
  toFun x := (⟨x+s x,by change s (x+s x)=x+s x; rw [map_add,hs]; abel⟩,
    ⟨x-s x,by change s (x-s x)=-(x-s x); rw [map_sub,hs]; abel⟩)
  map_zero' := by apply Prod.ext <;> apply Subtype.ext <;> simp
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · change (x+y)+s (x+y)=(x+s x)+(y+s y)
      rw [map_add]
      abel
    · change (x+y)-s (x+y)=(x-s x)+(y-s y)
      rw [map_add]
      abel

theorem plusMinusSum_trace (x : G) : plusMinusSum s (plusMinusTrace s hs x) = 2 • x := by
  change x+s x+(x-s x)=2 • x
  rw [two_nsmul]
  abel

theorem plusMinusTrace_sum (x : fixedPoints s × antiFixedPoints s) :
    plusMinusTrace s hs (plusMinusSum s x) = 2 • x := by
  obtain ⟨a,b⟩ := x
  have ha : s a.val=a.val := a.property
  have hb : s b.val=-b.val := b.property
  apply Prod.ext <;> apply Subtype.ext
  · change a.val+b.val+s (a.val+b.val)=2 • a.val
    rw [map_add,ha,hb,two_nsmul]
    abel
  · change a.val+b.val-s (a.val+b.val)=2 • b.val
    rw [map_add,ha,hb,two_nsmul]
    abel

end Involution

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "L" => QuadraticField d h

omit [NumberField K] in
theorem quadraticRoot_ne_zero : quadraticRoot d h ≠ 0 := by
  intro hz
  have hh := quadraticRoot_sq d h
  rw [hz,zero_pow (by decide)] at hh
  exact d.ne_zero ((algebraMap K L).injective (by simpa using hh.symm))

omit [NumberField K] in
theorem quadraticRoot_aut_neg (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) :
    σ (quadraticRoot d h) = -quadraticRoot d h := by
  have hh := congrArg σ (quadraticRoot_sq d h)
  rw [map_pow,AlgEquiv.commutes,← quadraticRoot_sq d h] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · exfalso
    apply hσ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    exact he
  · exact he

theorem quadraticAut_involutive (σ : L ≃ₐ[K] L) : ∀ z : L, σ (σ z)=z := by
  have he : σ*σ=1 := by
    have hcard := IsGalois.card_aut_eq_finrank (F:=K) (E:=L)
    rw [quadraticField_finrank d h] at hcard
    have hh := pow_orderOf_eq_one σ
    have hd : orderOf σ ∣ 2 := hcard ▸ orderOf_dvd_natCard (x:=σ)
    obtain ⟨k,hk⟩ := hd
    calc
      σ*σ = σ^2 := by rw [pow_two]
      _ = 1 := by rw [hk,pow_mul,hh,one_pow]
  intro z
  exact DFunLike.congr_fun he z

variable (p : Pair K)

def quadraticTwistChange : VariableChange L :=
  ⟨(Units.mk0 (quadraticRoot d h) (quadraticRoot_ne_zero d h))⁻¹,0,0,0⟩

omit [NumberField K] in
theorem quadraticTwistChange_eq :
    quadraticTwistChange d h • ((shortCurve p)⁄L) = (shortCurve (twistPair d p))⁄L := by
  have hr := quadraticRoot_sq d h
  ext
  all_goals simp [quadraticTwistChange,shortCurve,twistPair,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · left
    rw [show quadraticRoot d h ^ 4 = (quadraticRoot d h ^ 2)^2 by ring,hr]
    rfl
  · left
    rw [show quadraticRoot d h ^ 6 = (quadraticRoot d h ^ 2)^3 by ring,hr]
    rfl

def quadraticTwistPointEquiv :
    ((shortCurve (twistPair d p))⁄L).toAffine.Point ≃+ ((shortCurve p)⁄L).toAffine.Point := by
  let : ((shortCurve p)⁄L).IsElliptic := by
    change ((shortCurve p).map (algebraMap K L)).IsElliptic
    infer_instance
  exact (Affine.Point.equivOfEq (quadraticTwistChange_eq d h p).symm).trans
    (Affine.Point.equivVariableChange ((shortCurve p)⁄L) (quadraticTwistChange d h))

theorem quadraticTwistPointEquiv_some {x y : L} (hn : ((shortCurve (twistPair d p))⁄L).toAffine.Nonsingular x y) :
    ∃ hn' : ((shortCurve p)⁄L).toAffine.Nonsingular ((quadraticRoot d h)⁻¹^2*x) ((quadraticRoot d h)⁻¹^3*y),
      quadraticTwistPointEquiv d h p (.some x y hn) = .some _ _ hn' := by
  let W := (shortCurve p)⁄L
  let C := quadraticTwistChange d h
  let : W.IsElliptic := by
    change ((shortCurve p).map (algebraMap K L)).IsElliptic
    infer_instance
  have h₀ : (C • W).toAffine.Nonsingular x y := (quadraticTwistChange_eq d h p).symm ▸ hn
  have hh := Affine.equation_iff_nonsingular.mp
    ((Affine.variableChange_equation W.toAffine C x y).mpr (Affine.equation_iff_nonsingular.mpr h₀))
  have h₁ : W.toAffine.Nonsingular ((quadraticRoot d h)⁻¹^2*x) ((quadraticRoot d h)⁻¹^3*y) := by
    simpa [C,quadraticTwistChange] using hh
  refine ⟨h₁,?_⟩
  unfold quadraticTwistPointEquiv
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some,Affine.Point.some.injEq]
  simp [quadraticTwistChange]

theorem quadraticTwistPoint_anti (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
    (P : ((shortCurve (twistPair d p))⁄L).toAffine.Point) :
    finiteExtensionGaloisMap (shortCurve p) σ (quadraticTwistPointEquiv d h p P) =
      -(quadraticTwistPointEquiv d h p (finiteExtensionGaloisMap (shortCurve (twistPair d p)) σ P)) := by
  cases P with
  | zero => change finiteExtensionGaloisMap (shortCurve p) σ (quadraticTwistPointEquiv d h p 0) = -(quadraticTwistPointEquiv d h p (finiteExtensionGaloisMap (shortCurve (twistPair d p)) σ 0)); simp only [map_zero,neg_zero]
  | some x y hx =>
    obtain ⟨hn,he⟩ := quadraticTwistPointEquiv_some d h p hx
    rw [he]
    change Affine.Point.some (σ ((quadraticRoot d h)⁻¹^2*x)) (σ ((quadraticRoot d h)⁻¹^3*y)) _ =
      -(quadraticTwistPointEquiv d h p (.some (σ x) (σ y) _))
    obtain ⟨_,hf⟩ := quadraticTwistPointEquiv_some d h p (by
      exact (Affine.baseChange_nonsingular (shortCurve (twistPair d p)).toAffine σ.toAlgHom.injective x y).mpr hx)
    change Affine.Point.some (σ.toAlgHom ((quadraticRoot d h)⁻¹^2*x)) (σ.toAlgHom ((quadraticRoot d h)⁻¹^3*y)) _ =
      -(quadraticTwistPointEquiv d h p (.some (σ.toAlgHom x) (σ.toAlgHom y) _))
    rw [hf,Affine.Point.neg_some,Affine.Point.some.injEq]
    simp [map_mul,map_pow,map_inv₀,quadraticRoot_aut_neg d h σ hσ,Affine.negY,shortCurve]
    try ring

end SelmerRank
