import SelmerRank.ProjectiveLineGalois
import SelmerRank.SemilinearFixedBasis
import Mathlib.FieldTheory.Galois.Profinite

/-! Semilinear descent for a locally constant action of the absolute
Galois group. Only the stabilizer of the vector being averaged is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
noncomputable section

open Module Matrix Filter
open scoped Classical MatrixGroups Topology

namespace SelmerRank.CubicAbsoluteDescent

variable {K V : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K

structure Action (K V : Type) [Field K] [AddCommGroup V] [Module (AlgebraicClosure K) V] where
  act : GaloisAut K → V → V
  one : ∀ x, act 1 x = x
  mul : ∀ σ τ x, act (σ*τ) x = act σ (act τ x)
  add : ∀ σ x y, act σ (x+y) = act σ x + act σ y
  smul : ∀ σ (a : AlgebraicClosure K) x, act σ (a • x) = σ a • act σ x
  lc : ∀ x, IsLocallyConstant (fun σ => act σ x)

namespace Action
variable [AddCommGroup V] [Module (AlgebraicClosure K) V] (A : Action K V)

def fixed : Set V := {x | ∀ σ, A.act σ x = x}

theorem act_zero (σ : Γ) : A.act σ 0 = 0 := by
  simpa using A.smul σ 0 (0 : V)

theorem act_sum {ι : Type} (σ : Γ) (s : Finset ι) (v : ι → V) :
    A.act σ (∑ i ∈ s, v i) = ∑ i ∈ s, A.act σ (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [A.act_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,A.add,ih]

variable [CharZero K]

theorem finite_stabilizer (x : V) :
    ∃ E : FiniteGaloisIntermediateField K Ω, ∀ σ ∈ E.fixingSubgroup, A.act σ x = x := by
  have h : {σ : Γ | A.act σ x = x} ∈ 𝓝 (1:Γ) := by
    filter_upwards [(A.lc x).eventually_eq 1] with σ hσ
    exact hσ.trans (A.one x)
  exact (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp h

omit [CharZero K] in
theorem act_eq (E : FiniteGaloisIntermediateField K Ω) (x : V)
    (hx : ∀ σ ∈ E.fixingSubgroup, A.act σ x = x)
    {σ τ : Γ} (h : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E τ) :
    A.act σ x = A.act τ x := by
  have hker : τ⁻¹*σ ∈ (AlgEquiv.restrictNormalHom E).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv,h,inv_mul_cancel]
  rw [IntermediateField.restrictNormalHom_ker] at hker
  calc
    A.act σ x = A.act τ (A.act (τ⁻¹*σ) x) := by rw [←A.mul,mul_inv_cancel_left]
    _ = _ := by rw [hx _ hker]

theorem fixed_span : Submodule.span Ω A.fixed = ⊤ := by
  let S := Submodule.span Ω A.fixed
  let q := S.mkQ
  apply top_unique
  intro x _
  obtain ⟨E,hE⟩ := A.finite_stabilizer x
  let G := ↥E ≃ₐ[K] ↥E
  let : Fintype G := Fintype.ofFinite _
  let r : Γ →* G := AlgEquiv.restrictNormalHom E
  choose f hf using (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective Ω)
  let e : G → (↥E →ₐ[K] Ω) := fun τ => (IsScalarTower.toAlgHom K (↥E) Ω).comp τ.toAlgHom
  have he (τ : G) (a : E) : e τ a = f τ a := by
    have h := AlgEquiv.restrictNormal_commutes (f τ) E a
    change algebraMap (↥E) Ω (r (f τ) a) = f τ a at h
    rw [hf] at h
    exact h
  have hi : Function.Injective e := by
    intro τ γ h
    ext a
    exact congrArg (fun z : ↥E →ₐ[K] Ω => z a) h
  have havg (a : E) : (∑ τ : G, A.act (f τ) ((a:Ω) • x)) ∈ A.fixed := by
    intro σ
    rw [A.act_sum]
    simp_rw [←A.mul]
    have ha : ∀ δ ∈ E.fixingSubgroup, A.act δ ((a:Ω) • x) = (a:Ω) • x := by
      intro δ hδ
      rw [A.smul,hE δ hδ,(IntermediateField.mem_fixingSubgroup_iff _ _).mp hδ _ a.property]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (r σ))
      (fun τ => A.act (f τ) ((a:Ω) • x)))
    refine Finset.sum_congr rfl fun τ _ => A.act_eq E _ ha ?_
    change r (σ * f τ) = r (f (r σ * τ))
    rw [map_mul,hf,hf]
  have hzero (a : E) : ∑ τ : G, e τ a • q (A.act (f τ) x) = 0 := by
    have hs := Submodule.subset_span (R:=Ω) (havg a)
    have hq : q (∑ τ : G, A.act (f τ) ((a:Ω) • x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr hs
    simpa only [map_sum,A.smul,map_smul,he] using hq
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (forall_dual_apply_eq_zero_iff Ω (q x)).mp
  intro l
  have hlin : LinearIndependent Ω (fun τ : G => (e τ).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K (↥E) Ω).comp _ hi
  have hs : ∑ τ : G, l (q (A.act (f τ) x)) • (e τ).toLinearMap = 0 := by
    ext a
    simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.sum_apply,LinearMap.smul_apply,
      AlgHom.toLinearMap_apply,LinearMap.zero_apply,map_zero,mul_comm] using congrArg l (hzero a)
  have hz := Fintype.linearIndependent_iff.mp hlin _ hs (1:G)
  have ho : A.act (f (1:G)) x = x :=
    (A.act_eq E x hE (τ:=1) (by change r (f 1) = r 1; rw [hf,map_one])).trans (A.one x)
  rwa [ho] at hz

end Action

variable [CharZero K]

theorem fixed_basis {n : ℕ} (A : Action K (Fin n → Ω)) :
    ∃ B : Matrix (Fin n) (Fin n) Ω, B.det ≠ 0 ∧
      ∀ j σ, A.act σ (fun i => B i j) = (fun i => B i j) := by
  let b := Basis.ofSpan (A.fixed_span.ge)
  let : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card (linearIndepOn_empty Ω id |>.extend (Set.empty_subset A.fixed)) = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hc
  let b' := b.reindex e
  let B : Matrix (Fin n) (Fin n) Ω := Matrix.of fun i j => b' j i
  refine ⟨B,?_,?_⟩
  · intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hsum : ∑ j, v j • b' j = 0 := by
      funext i
      simpa [B,Matrix.mulVec,dotProduct,mul_comm] using congrFun he i
    exact hv (funext fun j => Fintype.linearIndependent_iff.mp b'.linearIndependent _ hsum j)
  · intro j σ
    have hb : b (e.symm j) ∈ A.fixed := Basis.ofSpan_subset A.fixed_span.ge ⟨_,rfl⟩
    change A.act σ (b' j) = b' j
    simpa [b'] using hb σ

section Hilbert
variable {n : ℕ}

omit [CharZero K] in
theorem eval_lc {ι : Type} [Finite ι] (x : ι → Ω) :
    IsLocallyConstant (fun σ : Γ => fun i => σ (x i)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i, τ (x i) = σ (x i) :=
    Filter.eventually_all.mpr fun i => (galoisEval_locallyConstant (x i)).eventually_eq σ
  exact h.mono fun _ ht => funext ht

def vectorAction (b : Γ → GL (Fin n) Ω) (hlc : IsLocallyConstant b)
    (hm : ∀ σ τ : Γ, b (σ*τ) = b σ * GeneralLinearGroup.map σ.toRingHom (b τ)) :
    Action K (Fin n → Ω) where
  act σ x := (b σ).val *ᵥ (fun i => σ (x i))
  one x := by
    have hb : b 1 = 1 := by
      apply mul_left_cancel (a:=b 1)
      rw [mul_one]
      have h1 : GeneralLinearGroup.map (1:Γ).toRingHom (b 1) = b 1 := Units.ext rfl
      have h := hm 1 1
      rw [one_mul,h1] at h
      exact h.symm
    rw [hb]
    exact Matrix.one_mulVec _
  mul σ τ x := by
    rw [hm,Units.val_mul]
    change ((b σ).val * (b τ).val.map σ.toRingHom) *ᵥ (fun i => σ (τ (x i))) = _
    rw [←Matrix.mulVec_mulVec]
    congr 1
    funext i
    exact (σ.toRingHom.map_mulVec _ _ i).symm
  add σ x y := by
    simp only [Pi.add_apply,map_add]
    exact Matrix.mulVec_add _ (fun i => σ (x i)) (fun i => σ (y i))
  smul σ a x := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact Matrix.mulVec_smul _ (σ a) (fun i => σ (x i))
  lc x := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hlc.eventually_eq σ,(eval_lc x).eventually_eq σ] with τ hb he
    rw [hb,he]

/-- Hilbert 90 with the inverse on the left, as used by the transport
from an elliptic curve to a ternary cubic. -/
theorem hilbert90 (b : Γ → GL (Fin n) Ω) (hlc : IsLocallyConstant b)
    (hm : ∀ σ τ : Γ, b (σ*τ) = b σ * GeneralLinearGroup.map σ.toRingHom (b τ)) :
    ∃ g : GL (Fin n) Ω, ∀ σ : Γ,
      g⁻¹ * GeneralLinearGroup.map σ.toRingHom g = b σ := by
  obtain ⟨B,hdet,hfix⟩ := fixed_basis (vectorAction b hlc hm)
  let U : GL (Fin n) Ω := GeneralLinearGroup.mkOfDetNeZero B hdet
  refine ⟨U⁻¹,?_⟩
  intro σ
  have he : b σ * GeneralLinearGroup.map σ.toRingHom U = U := by
    apply GeneralLinearGroup.ext
    intro i j
    exact congrFun (hfix j σ) i
  rw [inv_inv,map_inv]
  exact (mul_inv_eq_iff_eq_mul.mpr he.symm)

end Hilbert

end SelmerRank.CubicAbsoluteDescent
