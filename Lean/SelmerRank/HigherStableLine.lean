import SelmerRank.HigherTranslationData
import SelmerRank.CubicAbsoluteDescent

/-! A projective line fixed under a twisted action normalizes a
determinant-constrained pair. The weight of the central torus is one. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
variable {F E : Type} [Field F] [Field E]
variable (a b k : ℕ) (r s : ℤ) (hd : (a:ℤ)*k*r+(b:ℤ)*s=0)
local notation "N" T => MonoidHom.ker (matrixDetPair (F:=T) a b k)
local notation "G" T => matrixCentralQuotient (F:=T) a b k r s hd
local notation "π" => QuotientGroup.mk' (MonoidHom.range (matrixCentralTorus a b k r s hd))
local notation "Z" => matrixCentralTorus a b k r s hd

def secondProjective : (G F) →* PGL(Fin b,F) :=
  QuotientGroup.lift _ (ProjGenLinGroup.mk.comp ((MonoidHom.snd _ _).comp
    (matrixDetPair (F:=F) a b k).ker.subtype)) (by
    rintro _ ⟨u,rfl⟩
    change ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin b) (u^s)) = 1
    exact ProjGenLinGroup.mk_scalar _)

theorem second_projective_map (φ : F →+* E) (g : G F) :
    secondProjective a b k r s hd (matrixCentralQuotientMap a b k r s hd φ g) =
      ProjGenLinGroup.map φ (secondProjective a b k r s hd g) := by
  obtain ⟨u,rfl⟩ := (QuotientGroup.mk'_surjective (matrixCentralTorus a b k r s hd).range) g
  exact (ProjGenLinGroup.map_mk φ u.val.2).symm

def StableLine {K : Type} [Field K] (d : ℕ) (f : GaloisAut K → PGL(Fin d,AlgebraicClosure K)) :=
  ∃ x : Fin d → AlgebraicClosure K, x ≠ 0 ∧ ∀ σ, ∃ B : GL (Fin d) (AlgebraicClosure K),
    ProjGenLinGroup.mk B = f σ ∧ ∃ u : (AlgebraicClosure K)ˣ,
      B.val *ᵥ (σ.toRingHom ∘ x) = (u:AlgebraicClosure K) • x

theorem central_line_rep (x y : Fin b → F) (g : G F)
    (h : ∃ B : GL (Fin b) F, ProjGenLinGroup.mk B = secondProjective a b k r s hd g ∧
      ∃ u : Fˣ, B.val *ᵥ y = (u:F) • x) :
    ∃ p : N F, π p = g ∧ ∃ u : Fˣ, p.val.2.val *ᵥ y = (u:F) • x := by
  obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective (matrixCentralTorus a b k r s hd).range g
  obtain ⟨B,hB,u,hu⟩ := h
  change ProjGenLinGroup.mk B = ProjGenLinGroup.mk p.val.2 at hB
  obtain ⟨v,e⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hB
  refine ⟨p,rfl,u*v,?_⟩
  rw [←e,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←mulVec_mulVec,
    Matrix.diagonal_const_mulVec,mulVec_smul,hu,smul_smul,mul_comm]
  rfl

variable (e f : ℤ)
def lineWeight (p : N F) (u : Fˣ) := (GeneralLinearGroup.det p.val.1)^e * u^f

def NormalizedLine (x y : Fin b → F) (p : N F) : Prop :=
  ∃ u : Fˣ, p.val.2.val *ᵥ y = (u:F) • x ∧ lineWeight a b k e f p u = 1

theorem central_line_scale (p : N F) (z u : Fˣ) (x y : Fin b → F)
    (hu : p.val.2.val *ᵥ y = (u:F) • x) (hw : (a:ℤ)*r*e+s*f=1) :
    (p * Z z).val.2.val *ᵥ y = (↑(u*z^s):F) • x ∧ lineWeight a b k e f (p * Z z) (u*z^s) = lineWeight a b k e f p u*z := by
  constructor
  · change (p.val.2 * GeneralLinearGroup.scalar (Fin b) (z^s)).val *ᵥ y = _
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←mulVec_mulVec,
      Matrix.diagonal_const_mulVec,mulVec_smul,hu,smul_smul,mul_comm]
    rfl
  · change (GeneralLinearGroup.det (p.val.1 * GeneralLinearGroup.scalar (Fin a) (z^r)))^e *
      (u*z^s)^f = _
    rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin,←zpow_natCast,←_root_.zpow_mul,
      mul_zpow,mul_zpow,←_root_.zpow_mul,←_root_.zpow_mul]
    rw [show r*(a:ℤ)*e = (a:ℤ)*r*e by ring]
    rw [mul_mul_mul_comm,←_root_.zpow_add,hw,zpow_one]
    rfl

theorem normalized_exists (x y : Fin b → F) (g : G F)
    (h : ∃ B : GL (Fin b) F, ProjGenLinGroup.mk B = secondProjective a b k r s hd g ∧
      ∃ u : Fˣ, B.val *ᵥ y = (u:F) • x)
    (hw : (a:ℤ)*r*e+s*f=1) :
    ∃ p : N F, π p = g ∧ NormalizedLine a b k e f x y p := by
  obtain ⟨p,hp,u,hu⟩ := central_line_rep a b k r s hd x y g h
  let z := (lineWeight a b k e f p u)⁻¹
  obtain ⟨h₁,h₂⟩ := central_line_scale a b k r s hd e f p z u x y hu hw
  refine ⟨p * Z z,?_,u*z^s,h₁,h₂.trans (mul_inv_cancel _)⟩
  rw [map_mul,hp,show π (Z z) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩,mul_one]

theorem normalized_unique (x y : Fin b → F) (hx : x ≠ 0)
    (p q : N F) (h : π p = π q) (hp : NormalizedLine a b k e f x y p)
    (hq : NormalizedLine a b k e f x y q) (hw : (a:ℤ)*r*e+s*f=1) : p = q := by
  obtain ⟨u,hu,h₁⟩ := hp
  obtain ⟨v,hv,h₂⟩ := hq
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp
    (show π (p⁻¹*q) = 1 by rw [map_mul,map_inv,h,inv_mul_cancel])
  have he : q = p * Z z := by rw [hz,mul_inv_cancel_left]
  subst q
  obtain ⟨ha,hb⟩ := central_line_scale a b k r s hd e f p z u x y hu hw
  have hv' : v = u*z^s := Units.ext (smul_left_injective F hx (hv.symm.trans ha))
  rw [hv',hb,h₁,one_mul] at h₂
  rw [h₂,map_one,mul_one]

def projectiveRestriction {K L : Type} [Field K] [Field L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (d : ℕ)
    (f : GaloisAut K → PGL(Fin d,AlgebraicClosure K)) (σ : GaloisAut L) :
    PGL(Fin d,AlgebraicClosure L) :=
  ProjGenLinGroup.map i.toRingHom (f (restriction i σ))

/-- The local-global principle for the twisted projective space of a
locally constant projective cocycle. -/
def StableLineInput (K : Type) [Field K] [NumberField K] (d : ℕ) : Prop :=
  ∀ f : GaloisAut K → PGL(Fin d,AlgebraicClosure K), IsLocallyConstant f →
    (∀ σ τ, f (σ*τ) = f σ * ProjGenLinGroup.map σ.toRingHom (f τ)) →
    (∀ v : FinitePrime K, StableLine d (projectiveRestriction (finitePlaceEmbedding v) d f)) →
    (∀ v : NumberField.InfinitePlace K, StableLine d (projectiveRestriction (infinitePlaceEmbedding v) d f)) →
    StableLine d f

theorem normalized_mul (x y z : Fin b → F) (p q : N F)
    (hp : NormalizedLine a b k e f x y p) (hq : NormalizedLine a b k e f y z q) :
    NormalizedLine a b k e f x z (p*q) := by
  obtain ⟨u,hu,h₁⟩ := hp
  obtain ⟨v,hv,h₂⟩ := hq
  refine ⟨u*v,?_,?_⟩
  · change (p.val.2.val * q.val.2.val) *ᵥ z = _
    rw [←mulVec_mulVec,hv,mulVec_smul,hu,smul_smul,mul_comm]
    rfl
  · unfold lineWeight at h₁ h₂ ⊢
    change (GeneralLinearGroup.det (p.val.1 * q.val.1))^e * (u*v)^f = 1
    rw [map_mul,mul_zpow,mul_zpow,mul_mul_mul_comm,h₁,h₂,mul_one]

theorem normalized_map (φ : F →+* E) (x y : Fin b → F) (p : N F)
    (hp : NormalizedLine a b k e f x y p) :
    NormalizedLine a b k e f (φ ∘ x) (φ ∘ y) (matrixDetKernelMap a b k φ p) := by
  obtain ⟨u,hu,h₁⟩ := hp
  refine ⟨Units.map φ u,?_,?_⟩
  · funext i
    change (p.val.2.val.map φ *ᵥ (φ ∘ y)) i = φ (u:F) * φ (x i)
    rw [←φ.map_mulVec,hu]
    exact map_mul φ _ _
  · unfold lineWeight at h₁ ⊢
    change (GeneralLinearGroup.det (GeneralLinearGroup.map φ p.val.1))^e * (Units.map φ u)^f = 1
    rw [GeneralLinearGroup.map_det]
    let f₀ : Fˣ →* Eˣ := Units.map φ.toMonoidHom
    change (f₀ (GeneralLinearGroup.det p.val.1))^e * (f₀ u)^f = 1
    rw [←map_zpow f₀,←map_zpow f₀,←map_mul,h₁,map_one]

end SelmerRank.HigherSiegel
