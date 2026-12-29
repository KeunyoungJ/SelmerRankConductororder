import SelmerRank.CubicProjectiveDescent
import Mathlib.LinearAlgebra.CrossProduct

/-! A projective line stable under an index-at-most-two subgroup.
Its two conjugates either coincide or span an invariant plane. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.CubicBinaryDescent
open CubicProjectiveDescent
open CubicRational (gal)

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)
local notation "D" => GL (Fin 3) Ω
local notation "V" => Fin 3 → Ω

theorem cross_transform (A : Matrix (Fin 3) (Fin 3) Ω) (x y : V) :
    ((A *ᵥ x) ⨯₃ (A *ᵥ y)) ᵥ* A = A.det • (x ⨯₃ y) := by
  have h (z : V) : (show Matrix (Fin 3) (Fin 3) Ω from ![A *ᵥ z, A *ᵥ x, A *ᵥ y]) = (show Matrix (Fin 3) (Fin 3) Ω from ![z,x,y]) * A.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,mul_comm]
  ext i
  let z : V := Pi.single i 1
  have he : (((A *ᵥ x) ⨯₃ (A *ᵥ y)) ᵥ* A) ⬝ᵥ z = (A.det • (x ⨯₃ y)) ⬝ᵥ z := by
    rw [← dotProduct_mulVec,dotProduct_comm,triple_product_eq_det]
    change (show Matrix (Fin 3) (Fin 3) Ω from ![A *ᵥ z,A *ᵥ x,A *ᵥ y]).det = _
    rw [h,det_mul,det_transpose,
      smul_dotProduct,dotProduct_comm,triple_product_eq_det,smul_eq_mul,mul_comm]
  simpa [z] using he

def Carries (a : Γ → G) (σ : Γ) (x y : V) : Prop :=
  ∃ B : D, ProjGenLinGroup.mk B = a σ ∧ ∃ u : Ωˣ,
    B.val *ᵥ (fun i => σ (x i)) = (u:Ω) • y

theorem Carries.prod {a : Γ → G} (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ))
    {σ τ : Γ} {x y z : V} (h : Carries a σ y z) (h' : Carries a τ x y) :
    Carries a (σ*τ) x z := by
  obtain ⟨B,hB,u,hu⟩ := h
  obtain ⟨C,hC,v,hv⟩ := h'
  refine ⟨B * GeneralLinearGroup.map σ.toRingHom C,?_,(Units.map σ.toRingHom.toMonoidHom v)*u,?_⟩
  · rw [map_mul,←ProjGenLinGroup.map_mk,hB,hC,ha]
    rfl
  have he : C.val.map σ.toRingHom *ᵥ (fun i => (σ*τ) (x i)) =
      σ (v:Ω) • (fun i => σ (y i)) := by
    ext i
    exact (σ.toRingHom.map_mulVec C.val (fun j => τ (x j)) i).symm.trans
      ((congrArg σ (congrFun hv i)).trans (map_mul σ _ _))
  change (B.val * C.val.map σ.toRingHom) *ᵥ _ = (σ (v:Ω) * (u:Ω)) • z
  rw [←mulVec_mulVec, he, mulVec_smul,hu,smul_smul]

theorem Carries.align {a : Γ → G} {σ : Γ} {x y : V}
    (h : Carries a σ x y) (B : D) (hB : ProjGenLinGroup.mk B = a σ) :
    ∃ u : Ωˣ, B.val *ᵥ (fun i => σ (x i)) = (u:Ω) • y := by
  obtain ⟨C,hC,u,hu⟩ := h
  obtain ⟨v,hv⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (hB.trans hC.symm)
  rw [←hv,mul_scalar,smul_mulVec] at hu
  refine ⟨v⁻¹*u,?_⟩
  rw [Units.val_mul,← smul_smul,←hu,smul_smul,Units.inv_mul,one_smul]

theorem covector_of_pair (a : Γ → G) (x y : V) (h : x ⨯₃ y ≠ 0)
    (hp : ∀ σ, (Carries a σ x x ∧ Carries a σ y y) ∨
      (Carries a σ x y ∧ Carries a σ y x)) : StableCovector a := by
  refine ⟨x ⨯₃ y,h,?_⟩
  intro σ
  obtain ⟨B,hB⟩ := ProjGenLinGroup.mk_surjective (a σ)
  refine ⟨B,hB,?_⟩
  have he := cross_transform B.val (fun i => σ (x i)) (fun i => σ (y i))
  have hm : (fun i => σ (x i)) ⨯₃ (fun i => σ (y i)) = fun i => σ ((x ⨯₃ y) i) := by
    ext i
    fin_cases i <;> simp [cross_apply]
  rw [hm,← GeneralLinearGroup.val_det_apply] at he
  rcases hp σ with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · obtain ⟨u,hu⟩ := hx.align B hB
    obtain ⟨v,hv⟩ := hy.align B hB
    rw [hu,hv,map_smul crossProduct,LinearMap.smul_apply,map_smul,smul_smul,smul_vecMul] at he
    refine ⟨(u*v)⁻¹ * GeneralLinearGroup.det B,?_⟩
    rw [Units.val_mul,← smul_smul,← he,smul_smul,← Units.val_mul u v,Units.inv_mul,one_smul]
  · obtain ⟨u,hu⟩ := hx.align B hB
    obtain ⟨v,hv⟩ := hy.align B hB
    rw [hu,hv,map_smul crossProduct,LinearMap.smul_apply,map_smul,smul_smul,← cross_anticomm,
      smul_neg,neg_vecMul,smul_vecMul] at he
    refine ⟨-(u*v)⁻¹ * GeneralLinearGroup.det B,?_⟩
    rw [Units.val_mul,Units.val_neg,← smul_smul,← he,neg_smul,smul_neg,smul_smul,
      ← Units.val_mul u v,Units.inv_mul,one_smul,neg_neg]

theorem from_subgroup [CharZero K] (a : Γ → G) (hla : IsLocallyConstant a)
    (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (H : Subgroup Γ)
    (hH : ∀ τ ∉ H, ∀ σ, (σ ∈ H ∧ τ⁻¹*σ*τ ∈ H) ∨ (σ*τ ∈ H ∧ τ⁻¹*σ ∈ H))
    (x : V) (hx : x ≠ 0) (hp : ∀ σ ∈ H, Carries a σ x x) : Trivial a := by
  apply (trivial_iff_stable a hla ha).mpr
  by_cases h : ∀ σ, Carries a σ x x
  · exact Or.inl ⟨x,hx,h⟩
  obtain ⟨τ,hτ⟩ := not_forall.mp h
  have ht : τ ∉ H := fun h => hτ (hp τ h)
  obtain ⟨B,hB⟩ := ProjGenLinGroup.mk_surjective (a τ)
  let y := B.val *ᵥ (fun i => τ (x i))
  have hy : Carries a τ x y := ⟨B,hB,1,(one_smul Ω y).symm⟩
  have descend (σ : Γ) (z : V) (hc : Carries a (σ*τ) x z) : Carries a σ y z := by
    obtain ⟨C,hC⟩ := ProjGenLinGroup.mk_surjective (a σ)
    obtain ⟨u,hu⟩ := hc.align (C * GeneralLinearGroup.map σ.toRingHom B)
      (by rw [map_mul,←ProjGenLinGroup.map_mk,hC,hB,ha]; rfl)
    refine ⟨C,hC,u,?_⟩
    change (C.val * B.val.map σ.toRingHom) *ᵥ _ = _ at hu
    rw [←mulVec_mulVec] at hu
    have hv : B.val.map σ.toRingHom *ᵥ (fun i => (σ*τ) (x i)) =
        (fun i => σ (y i)) := by
      ext i
      exact (σ.toRingHom.map_mulVec B.val (fun j => τ (x j)) i).symm
    exact (congrArg (C.val *ᵥ ·) hv).symm.trans hu
  have hy' : y ≠ 0 := by
    intro he
    have hi := (mulVec_injective_iff_isUnit (A:=B.val)).mpr (⟨B,rfl⟩)
    have hz := hi (he.trans (mulVec_zero B.val).symm)
    apply hx
    ext i
    exact τ.injective ((congrFun hz i).trans (map_zero τ).symm)
  have hn : x ⨯₃ y ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent,LinearIndependent.pair_iff' hx]
    intro r hr
    have hr' : r ≠ 0 := fun e => hy' (hr.symm.trans (by rw [e,zero_smul]))
    exact hτ ⟨B,hB,Units.mk0 r hr',hr.symm⟩
  right
  apply covector_of_pair a x y hn
  intro σ
  rcases hH τ ht σ with ⟨hσ,he⟩ | ⟨hσ,he⟩
  · refine Or.inl ⟨hp σ hσ,descend σ y ?_⟩
    simpa [← mul_assoc] using hy.prod ha (hp _ he)
  · refine Or.inr ⟨?_,descend σ x (hp _ hσ)⟩
    simpa using hy.prod ha (hp _ he)

end SelmerRank.CubicBinaryDescent
