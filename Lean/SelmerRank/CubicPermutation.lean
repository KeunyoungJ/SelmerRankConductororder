import SelmerRank.CubicAbsoluteDescent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.FieldTheory.Galois.Infinite

/-! The even part of a transitive degree-three Galois permutation
and its two fixed fields. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
open Equiv Filter
open scoped Classical Topology

namespace SelmerRank.CubicPermutation

abbrev S₃ := Equiv.Perm (Fin 3)
def rot : S₃ := Equiv.addRight 1

@[simp] theorem rot_apply (i : Fin 3) : rot i = i + 1 := rfl
theorem rot_cube : rot^3 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

theorem sign_rot : Equiv.Perm.sign rot = 1 := by
  have he : rot = swap 0 1 * swap 1 2 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  rw [he,map_mul,Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide)]
  simp

theorem ext_iff (σ τ : S₃) : σ = τ ↔ σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨ha,hb,hc⟩
    apply Equiv.ext
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

theorem cases (τ : S₃) :
    τ = 1 ∨ τ = rot ∨ τ = rot^2 ∨ τ = swap 0 1 ∨ τ = swap 0 2 ∨ τ = swap 1 2 := by
  simp only [ext_iff]
  have h01 := τ.injective.ne (by decide : (0:Fin 3) ≠ 1)
  have h02 := τ.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have h12 := τ.injective.ne (by decide : (1:Fin 3) ≠ 2)
  generalize τ 0 = a at *
  generalize τ 1 = b at *
  generalize τ 2 = c at *
  clear τ
  revert a b c
  decide

theorem even_cases (τ : S₃) (h : Equiv.Perm.sign τ = 1) :
    τ = 1 ∨ τ = rot ∨ τ = rot^2 := by
  rcases cases τ with hτ|hτ|hτ|hτ|hτ|hτ
  · exact Or.inl hτ
  · exact Or.inr (Or.inl hτ)
  · exact Or.inr (Or.inr hτ)
  all_goals
    rw [hτ,Equiv.Perm.sign_swap (by decide)] at h
    exact ((show (-1:ℤˣ) ≠ 1 by decide) h).elim

theorem fixed_of_odd (τ : S₃) (h : Equiv.Perm.sign τ ≠ 1) : ∃ i, τ i = i := by
  rcases cases τ with hτ|hτ|hτ|hτ|hτ|hτ
  · exact (h (hτ ▸ map_one _)).elim
  · exact (h (hτ ▸ sign_rot)).elim
  · exact (h (by rw [hτ,map_pow,sign_rot,one_pow])).elim
  · exact ⟨2,hτ ▸ by decide⟩
  · exact ⟨1,hτ ▸ by decide⟩
  · exact ⟨0,hτ ▸ by decide⟩

section Group
variable {G : Type} [Group G] (ρ : G →* S₃)

def U : Subgroup G := ρ.ker
def H : Subgroup G := (Equiv.Perm.sign.comp ρ).ker

theorem U_le_H : U ρ ≤ H ρ := by
  intro g hg
  change ρ g = 1 at hg
  change Equiv.Perm.sign (ρ g) = 1
  rw [hg,map_one]

theorem H_cases {s : G} (hs : s ∈ H ρ) : ρ s = 1 ∨ ρ s = rot ∨ ρ s = rot^2 :=
  even_cases _ hs

theorem H_apply {s : G} (hs : s ∈ H ρ) (i : Fin 3) :
    ρ s (rot i) = rot (ρ s i) := by
  rcases H_cases ρ hs with h|h|h <;> rw [h] <;> rfl

theorem exists_rot (hn : ¬∃ i, ∀ s, ρ s i = i) : ∃ s, ρ s = rot := by
  by_contra hr
  have ht (s : G) (hs : Equiv.Perm.sign (ρ s) = 1) : ρ s = 1 := by
    rcases even_cases _ hs with h|h|h
    · exact h
    · exact (hr ⟨s,h⟩).elim
    · apply False.elim
      apply hr
      refine ⟨s⁻¹,?_⟩
      rw [map_inv,h,inv_eq_iff_mul_eq_one,←pow_succ,rot_cube]
  have hne : ∃ s, ρ s ≠ 1 := by
    by_contra! h
    exact hn ⟨0,fun s => by rw [h]; rfl⟩
  obtain ⟨s,hs⟩ := hne
  have ho := mt (ht s) hs
  obtain ⟨i,hi⟩ := fixed_of_odd _ ho
  apply hn
  refine ⟨i,?_⟩
  intro t
  by_cases he : Equiv.Perm.sign (ρ t) = 1
  · rw [ht t he]
    rfl
  have hsgn : Equiv.Perm.sign (ρ t) = Equiv.Perm.sign (ρ s) :=
    ((Int.units_eq_one_or _).resolve_left he).trans ((Int.units_eq_one_or _).resolve_left ho).symm
  have h := ht (t*s⁻¹) (by rw [map_mul,map_inv,map_mul,map_inv,hsgn,mul_inv_cancel])
  rw [map_mul,map_inv,mul_inv_eq_one] at h
  rwa [h]

theorem H_index : (H ρ).index ≤ 2 := by
  rw [H,Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans (by
    rw [Nat.card_eq_fintype_card,Fintype.card_units_int])

theorem H_rot {s : G} (h : ρ s = rot) : s ∈ H ρ := by
  change Equiv.Perm.sign (ρ s) = 1
  rw [h,sign_rot]

theorem even_ext (f g : S₃) (hf : Equiv.Perm.sign f = 1) (hg : Equiv.Perm.sign g = 1)
    (h : f 0 = g 0) : f = g := by
  rcases even_cases _ hf with rfl|rfl|rfl <;>
    rcases even_cases _ hg with rfl|rfl|rfl <;>
    first | rfl | exact (by revert h; decide)

theorem relIndex_three {s : G} (hs : ρ s = rot) : (U ρ).relIndex (H ρ) = 3 := by
  let r : H ρ →* S₃ := ρ.comp (H ρ).subtype
  change r.ker.index = 3
  rw [Subgroup.index_ker]
  let f : r.range → Fin 3 := fun p => p.val 0
  have hi : Function.Injective f := by
    rintro ⟨p,⟨a,rfl⟩⟩ ⟨q,⟨b,rfl⟩⟩ h
    exact Subtype.ext (even_ext _ _ a.property b.property h)
  have hu : Function.Surjective f := by
    let a : H ρ := ⟨s,H_rot ρ hs⟩
    have ha : r a = rot := hs
    intro i
    fin_cases i
    · exact ⟨⟨1,⟨1,r.map_one⟩⟩,rfl⟩
    · exact ⟨⟨r a,⟨a,rfl⟩⟩,by change r a 0 = _; rw [ha]; rfl⟩
    · exact ⟨⟨r (a*a),⟨a*a,rfl⟩⟩,by change r (a*a) 0 = _; rw [map_mul,ha]; rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)).trans (Nat.card_fin _)

end Group

variable {K : Type} [Field K] (ρ : GaloisAut K →* S₃)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K

def E : IntermediateField K Ω := IntermediateField.fixedField (H ρ)
def L : IntermediateField K Ω := IntermediateField.fixedField (U ρ)

theorem E_le_L : E ρ ≤ L ρ := IntermediateField.fixedField_le (U_le_H ρ)

scoped instance alg : Algebra (E ρ) (L ρ) := (IntermediateField.inclusion (E_le_L ρ)).toAlgebra

scoped instance tower : IsScalarTower K (E ρ) (L ρ) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance towerTop : IsScalarTower (E ρ) (L ρ) Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algebraMap_coe (x : E ρ) :
    (algebraMap (E ρ) (L ρ) x : Ω) = x := rfl

theorem E_fixed (x : E ρ) (s : Γ) (hs : s ∈ H ρ) : s (x:Ω) = x :=
  (IntermediateField.mem_fixedField_iff _ _).mp x.property s hs

theorem L_fixed (x : L ρ) (s : Γ) (hs : s ∈ U ρ) : s (x:Ω) = x :=
  (IntermediateField.mem_fixedField_iff _ _).mp x.property s hs

section Descent
variable [CharZero K]

theorem fixed_data {J : Subgroup Γ} [J.Normal] (ho : IsOpen (J : Set Γ)) :
    (IntermediateField.fixedField J).fixingSubgroup = J ∧
    FiniteDimensional K (IntermediateField.fixedField J) ∧ IsGalois K (IntermediateField.fixedField J) ∧
    Module.finrank K (IntermediateField.fixedField J) = J.index := by
  let H' : ClosedSubgroup Γ := ⟨J,J.isClosed_of_isOpen ho⟩
  have he : (IntermediateField.fixedField J).fixingSubgroup = J :=
    InfiniteGalois.fixingSubgroup_fixedField H'
  obtain ⟨hf,hg⟩ :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField J)).mp
      (by rw [he]; exact ⟨ho,inferInstance⟩)
  refine ⟨he,hf,hg,?_⟩
  let : H'.Normal := (inferInstance : J.Normal)
  rw [← IsGalois.card_aut_eq_finrank,Subgroup.index_eq_card]
  exact Nat.card_congr (InfiniteGalois.normalAutEquivQuotient H').toEquiv.symm

theorem E_data (hl : IsLocallyConstant ρ) :
    (E ρ).fixingSubgroup = H ρ ∧
    FiniteDimensional K (E ρ) ∧ IsGalois K (E ρ) ∧ Module.finrank K (E ρ) = (H ρ).index :=
  by
    have hs : IsLocallyConstant (Equiv.Perm.sign.comp ρ) :=
      hl.comp (fun τ : S₃ => Equiv.Perm.sign τ)
    exact fixed_data (J:=(Equiv.Perm.sign.comp ρ).ker) (hs.isOpen_fiber 1)

theorem L_data (hl : IsLocallyConstant ρ) :
    (L ρ).fixingSubgroup = U ρ ∧
    FiniteDimensional K (L ρ) ∧ IsGalois K (L ρ) ∧ Module.finrank K (L ρ) = (U ρ).index :=
  fixed_data (J:=ρ.ker) (hl.isOpen_fiber 1)

theorem degree_E (hl : IsLocallyConstant ρ) : Module.finrank K (E ρ) ≤ 2 :=
  (E_data ρ hl).2.2.2.le.trans (H_index ρ)

theorem degree_L (hl : IsLocallyConstant ρ) {s : Γ} (hs : ρ s = rot) :
    Module.finrank (E ρ) (L ρ) = 3 := by
  obtain ⟨_,hf,_,he⟩ := E_data ρ hl
  have hmul := Subgroup.relIndex_mul_index (U_le_H ρ)
  rw [relIndex_three ρ hs,←he,←(L_data ρ hl).2.2.2,←Module.finrank_mul_finrank K (E ρ) (L ρ),
    mul_comm 3] at hmul
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul.symm

theorem galois_L (hl : IsLocallyConstant ρ) : IsGalois (E ρ) (L ρ) := by
  let : IsGalois K (L ρ) := (L_data ρ hl).2.2.1
  exact IsGalois.tower_top_of_isGalois K (E ρ) (L ρ)

end Descent

section Automorphism
variable [Normal K (L ρ)]

def auto (s : Γ) (hs : s ∈ H ρ) : L ρ ≃ₐ[E ρ] L ρ :=
  AlgEquiv.ofRingEquiv (f:=(s.restrictNormal (L ρ)).toRingEquiv) (by
    intro x
    apply Subtype.ext
    exact (s.restrictNormal_commutes (L ρ) _).trans (E_fixed ρ x s hs))

theorem auto_apply (s : Γ) (hs : s ∈ H ρ) (x : L ρ) :
    (auto ρ s hs x : Ω) = s (x:Ω) := s.restrictNormal_commutes (L ρ) x

theorem auto_ne_one [CharZero K] (hl : IsLocallyConstant ρ)
    (s : Γ) (hs : s ∈ H ρ) (hrot : ρ s = rot) : auto ρ s hs ≠ 1 := by
  intro he
  have hu : s ∈ U ρ := by
    rw [←(L_data ρ hl).1, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := auto_apply ρ s hs ⟨x,hx⟩
    rw [he] at h
    exact h.symm
  change ρ s = 1 at hu
  have h0 : rot 0 = 0 := by rw [←hrot,hu]; rfl
  exact (by decide : rot 0 ≠ 0) h0


theorem auto_pow_apply (s : Γ) (hs : s ∈ H ρ) (n : ℕ) (x : L ρ) :
    ((auto ρ s hs ^ n) x : Ω) = (s ^ n) (x:Ω) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (auto_apply ρ s hs _).trans (congrArg s ih)

theorem restrict_eq_auto_pow (s₀ : Γ) (hs₀ : s₀ ∈ H ρ) (hrot : ρ s₀ = rot)
    (s : Γ) (hs : s ∈ H ρ) :
    ∃ j : Fin 3, ρ s = rot ^ j.val ∧
      ∀ x : L ρ, s (x:Ω) = ((auto ρ s₀ hs₀ ^ j.val) x : Ω) := by
  have hj : ∃ j : Fin 3, ρ s = rot ^ j.val := by
    rcases H_cases ρ hs with h|h|h
    · exact ⟨0,h.trans (pow_zero _).symm⟩
    · exact ⟨1,h.trans (pow_one _).symm⟩
    · exact ⟨2,h⟩
  obtain ⟨j,hj⟩ := hj
  refine ⟨j,hj,?_⟩
  intro x
  have hu : (s₀ ^ j.val)⁻¹ * s ∈ U ρ := by
    change ρ _ = 1
    rw [map_mul,map_inv,map_pow,hrot,hj,inv_mul_cancel]
  rw [auto_pow_apply]
  have he := L_fixed ρ x _ hu
  change (s₀ ^ j.val).symm (s (x:Ω)) = x at he
  exact (s₀ ^ j.val).symm_apply_eq.mp he

end Automorphism

end SelmerRank.CubicPermutation
