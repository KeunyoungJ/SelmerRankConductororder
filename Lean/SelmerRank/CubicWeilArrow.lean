import SelmerRank.CubicWeilFinite
import SelmerRank.CubicWeilArch

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.CubicWeilFinite

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

abbrev Ideals (m : ℕ) (K : Type) [Field K] [NumberField K] := Fin m → IdealUnit K

def VecMem (A : Ideals m K) (x : Fin m → K) := ∀ i, x i ∈ (A i).val

def Maps (A B : Ideals m K) (γ : GL (Fin m) K) :=
  ∀ i j, γ.val i j ∈ (A i / B j).val

/-- A rational isomorphism from the source lattice B to the target lattice A. -/
def Arrow (A B : Ideals m K) (γ : GL (Fin m) K) :=
  Maps A B γ ∧ Maps B A γ⁻¹

theorem mem_div (I J : IdealUnit K) (r : K) :
    r ∈ (I/J).val ↔ ∀ x ∈ J.val, r*x ∈ I.val := by
  rw [Units.val_div_eq_div_val,FractionalIdeal.mem_div_iff_of_ne_zero J.ne_zero]

variable {A B C : Ideals m K} {γ δ : GL (Fin m) K}

theorem Maps.mulVec (h : Maps A B γ) {x : Fin m → K} (hx : VecMem B x) :
    VecMem A (γ.val *ᵥ x) := by
  intro i
  change (∑ j, γ.val i j * x j) ∈ ((A i).val : Submodule (𝓞 K) K)
  exact Submodule.sum_mem _ fun j _ => (mem_div _ _ _).mp (h i j) _ (hx j)

theorem maps_iff :
    Maps A B γ ↔ ∀ x, VecMem B x → VecMem A (γ.val *ᵥ x) := by
  refine ⟨fun h _ => h.mulVec,?_⟩
  intro h i j
  apply (mem_div _ _ _).mpr
  intro x hx
  have h' : VecMem B (Pi.single j x) := by
    intro k
    by_cases hk : k = j
    · simpa [hk] using hx
    · rw [Pi.single_eq_of_ne hk]
      exact FractionalIdeal.zero_mem _
  simpa [Matrix.mulVec_single,mul_comm] using h _ h' i

theorem Maps.mul (h : Maps A B γ) (h' : Maps B C δ) : Maps A C (γ * δ) := by
  apply maps_iff.mpr
  intro x hx
  rw [Units.val_mul,← Matrix.mulVec_mulVec]
  exact h.mulVec (h'.mulVec hx)

theorem Arrow.one (A : Ideals m K) : Arrow A A 1 := by
  have h : Maps A A 1 := maps_iff.mpr (by simp)
  exact ⟨h,by rw [inv_one]; exact h⟩

theorem Arrow.inv (h : Arrow A B γ) : Arrow B A γ⁻¹ := ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem Arrow.mul (h : Arrow A B γ) (h' : Arrow B C δ) : Arrow A C (γ * δ) :=
  ⟨h.1.mul h'.1,by rw [_root_.mul_inv_rev]; exact h'.2.mul h.2⟩

theorem Arrow.mem_iff (h : Arrow A B γ) (x : Fin m → K) :
    VecMem A (γ.val *ᵥ x) ↔ VecMem B x := by
  refine ⟨fun hx => ?_,h.1.mulVec⟩
  have he := h.2.mulVec hx
  rwa [Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec] at he


theorem Arrow.eq (h : Arrow A B 1) : A = B := by
  funext i
  have h' : Maps B A 1 := by simpa using h.2
  apply Units.ext
  apply le_antisymm
  · intro x hx
    simpa using (mem_div _ _ _).mp (h' i i) x hx
  · intro x hx
    simpa using (mem_div _ _ _).mp (h.1 i i) x hx

private theorem prod_mem (D : Ideals m K) (y : Fin m → K) (hy : VecMem D y)
    (S : Finset (Fin m)) : (∏ i ∈ S, y i) ∈ (∏ i ∈ S, D i).val := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,Units.val_one]
    exact FractionalIdeal.one_mem_one (𝓞 K)⁰
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Units.val_mul]
    exact FractionalIdeal.mul_mem_mul (hy i) ih

theorem Maps.det (h : Maps A B γ) :
    γ.val.det ∈ ((∏ i, A i) / ∏ i, B i).val := by
  rw [Matrix.det_apply]
  let D := (((∏ i, A i) / ∏ i, B i).val : Submodule (𝓞 K) K)
  apply D.sum_mem
  intro σ _
  have hσ : (∏ i, γ.val (σ i) i) ∈ D := by
    have ht := prod_mem (fun i => A (σ i)/B i) (fun i => γ.val (σ i) i)
      (fun i => h (σ i) i) Finset.univ
    rw [Finset.prod_div_distrib,Equiv.prod_comp σ A] at ht
    exact ht
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h'
  · simpa [h'] using hσ
  · simpa [h'] using D.neg_mem hσ

/-- The determinant transforms the product ideal exactly. -/
theorem Arrow.det_ideal (h : Arrow A B γ) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ γ.val.det * (∏ i, B i).val = (∏ i, A i).val := by
  apply le_antisymm
  · exact FractionalIdeal.spanSingleton_mul_le_iff.mpr ((mem_div _ _ _).mp h.1.det)
  · apply FractionalIdeal.le_spanSingleton_mul_iff.mpr
    intro a ha
    refine ⟨_,(mem_div _ _ _).mp h.2.det a ha,?_⟩
    rw [← mul_assoc,← Matrix.det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one,one_mul]

theorem Arrow.norm (h : Arrow A B γ) :
    |(Algebra.norm ℚ γ.val.det : ℝ)| * (∏ i, norm (B i)) = ∏ i, norm (A i) := by
  have he := congrArg (fun I : NFFractionalIdeal K => (FractionalIdeal.absNorm I : ℝ)) h.det_ideal
  have hp (D : Ideals m K) : (∏ i, D i).val = ∏ i, (D i).val := map_prod (Units.coeHom _) D _
  simpa only [hp,map_mul,FractionalIdeal.absNorm_span_singleton,Rat.cast_mul,Rat.cast_abs,
    map_prod,Rat.cast_prod,CubicWeilFinite.norm] using he


section Block
variable {F : Type} [Field F]

def e₁ (F : Type) [Field F] : Fin 3 → F := Pi.single 0 1

def block (r : Fin 2 → F) (H : GL (Fin 2) F) : GL (Fin 3) F :=
  GeneralLinearGroup.mkOfDetNeZero
    !![1, r 0, r 1; 0, H.val 0 0, H.val 0 1; 0, H.val 1 0, H.val 1 1] (by
      simpa [Matrix.det_fin_three,Matrix.det_fin_two] using H.det_ne_zero)

theorem block_det (r : Fin 2 → F) (H : GL (Fin 2) F) :
    (block r H).val.det = H.val.det := by
  simp [block,Matrix.det_fin_three,Matrix.det_fin_two]

theorem block_mul (r s : Fin 2 → F) (H G : GL (Fin 2) F) :
    block r H * block s G = block (s + r ᵥ* G.val) (H * G) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,
      add_assoc]

theorem block_one : block (0 : Fin 2 → F) 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_inv (r : Fin 2 → F) (H : GL (Fin 2) F) :
    (block r H)⁻¹ = block (-(r ᵥ* (H⁻¹).val)) H⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [block_mul,neg_add_cancel,mul_inv_cancel,block_one]

theorem block_succ_succ (r : Fin 2 → F) (H : GL (Fin 2) F) (i j : Fin 2) :
    (block r H).val i.succ j.succ = H.val i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem block_zero_succ (r : Fin 2 → F) (H : GL (Fin 2) F) (j : Fin 2) :
    (block r H).val 0 j.succ = r j := by
  fin_cases j <;> rfl

theorem block_succ_zero (r : Fin 2 → F) (H : GL (Fin 2) F) (i : Fin 2) :
    (block r H).val i.succ 0 = 0 := by
  fin_cases i <;> rfl

theorem block_inj {r s : Fin 2 → F} {H G : GL (Fin 2) F} :
    block r H = block s G ↔ r = s ∧ H = G := by
  constructor
  · intro h
    constructor
    · exact funext fun i => by rw [← block_zero_succ r H,← block_zero_succ s G,h]
    · apply Units.ext
      ext i j
      rw [← block_succ_succ r H,← block_succ_succ s G,h]
  · rintro ⟨rfl,rfl⟩
    rfl

theorem block_e₁ (r : Fin 2 → F) (H : GL (Fin 2) F) :
    (block r H).val *ᵥ e₁ F = e₁ F := by
  rw [e₁,Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> rfl

theorem stabilizer_iff (g : GL (Fin 3) F) :
    g.val *ᵥ e₁ F = e₁ F ↔ ∃ r H, g = block r H := by
  constructor
  · intro h
    rw [e₁,Matrix.mulVec_single_one] at h
    have h₀ : g.val 0 0 = 1 := congrFun h 0
    have h₁ : g.val 1 0 = 0 := congrFun h 1
    have h₂ : g.val 2 0 = 0 := congrFun h 2
    let G := g.val.submatrix Fin.succ Fin.succ
    have hd : G.det ≠ 0 := by
      simpa [G,Matrix.det_fin_two,Matrix.det_fin_three,h₀,h₁,h₂] using g.det_ne_zero
    refine ⟨fun i => g.val 0 i.succ,GeneralLinearGroup.mkOfDetNeZero G hd,?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₀ | exact h₁ | exact h₂
  · rintro ⟨r,H,rfl⟩
    exact block_e₁ r H

theorem block_map {E : Type} [Field E] (f : F →+* E) (r : Fin 2 → F) (H : GL (Fin 2) F) :
    GeneralLinearGroup.map f (block r H) =
      block (fun i => f (r i)) (GeneralLinearGroup.map f H) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply,block]

theorem block_arch {E : Type} [NontriviallyNormedField E] (r : Fin 2 → E) (H : GL (Fin 2) E) :
    (block r H).val = CubicWeilArch.block (r,fun i j => H.val i j) := rfl

end Block


def split (I : IdealUnit K) (L : Lower K) : Ideals 3 K := Fin.cons I L

theorem split_zero (I : IdealUnit K) (L : Lower K) : split I L 0 = I := rfl

theorem split_succ (I : IdealUnit K) (L : Lower K) (i : Fin 2) :
    split I L i.succ = L i := by rw [split,Fin.cons_succ]

theorem vecMem_e₁ (I : IdealUnit K) (L : Lower K) :
    VecMem (split I L) (e₁ K) ↔ (1:K) ∈ I.val := by
  constructor
  · exact fun h => h 0
  · intro h i
    refine Fin.cases h (fun j => ?_) i
    rw [e₁,Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    exact FractionalIdeal.zero_mem _

theorem maps_block_iff (I J : IdealUnit K) (L M : Lower K) (r : Fin 2 → K)
    (H : GL (Fin 2) K) :
    Maps (split I L) (split J M) (block r H) ↔
      J.val ≤ I.val ∧ (∀ i, r i ∈ (I / M i).val) ∧ Maps L M H := by
  constructor
  · intro h
    refine ⟨?_,fun i => ?_,fun i j => ?_⟩
    · intro x hx
      have he := (mem_div _ _ _).mp (h 0 0) x hx
      change (1:K)*x ∈ I.val at he
      rwa [one_mul] at he
    · simpa only [split_zero,split_succ,block_zero_succ] using h 0 i.succ
    · simpa only [split_succ,block_succ_succ] using h i.succ j.succ
  · rintro ⟨h,hr,hH⟩ i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        apply (mem_div _ _ _).mpr
        intro x hx
        change (1:K)*x ∈ I.val
        rw [one_mul]
        exact h hx
      | succ j => rw [split_zero,split_succ,block_zero_succ]; exact hr j
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [block_succ_zero]; exact FractionalIdeal.zero_mem _
      | succ j => rw [split_succ,split_succ,block_succ_succ]; exact hH i j

theorem row_comp {I : IdealUnit K} {L M : Lower K} {r : Fin 2 → K} {H : GL (Fin 2) K}
    (hr : ∀ i, r i ∈ (I / L i).val) (hH : Maps L M H) (j : Fin 2) :
    (r ᵥ* H.val) j ∈ (I / M j).val := by
  apply (mem_div _ _ _).mpr
  intro x hx
  rw [Matrix.vecMul,dotProduct,Finset.sum_mul]
  change (∑ i, r i * H.val i j * x) ∈ (I.val : Submodule (𝓞 K) K)
  apply Submodule.sum_mem
  intro i _
  rw [mul_assoc]
  exact (mem_div _ _ _).mp (hr i) _ ((mem_div _ _ _).mp (hH i j) x hx)

/-- An e₁-stabilizer arrow has no free choice of the first ideal.
The translation ideal in the top row uses the source lower lattice. -/
theorem arrow_block_iff (I J : IdealUnit K) (L M : Lower K) (r : Fin 2 → K)
    (H : GL (Fin 2) K) :
    Arrow (split I L) (split J M) (block r H) ↔
      I = J ∧ (∀ i, r i ∈ (I / M i).val) ∧ Arrow L M H := by
  rw [Arrow,block_inv,maps_block_iff,maps_block_iff]
  constructor
  · rintro ⟨⟨h₁,hr,hH⟩,h₂,_,hH'⟩
    exact ⟨Units.ext (le_antisymm h₂ h₁),hr,hH,hH'⟩
  · rintro ⟨rfl,hr,hH,hH'⟩
    refine ⟨⟨le_rfl,hr,hH⟩,le_rfl,fun i => ?_,hH'⟩
    exact ((I/L i).val : Submodule (𝓞 K) K).neg_mem (row_comp hr hH' i)

theorem marked_arrow_iff (J J' : IntegralContent K) (L M : Lower K) (g : GL (Fin 3) K) :
    Arrow (split (first J) L) (split (first J') M) g ∧ g.val *ᵥ e₁ K = e₁ K ↔
      J = J' ∧ ∃ (r : Fin 2 → K) (H : GL (Fin 2) K), g = block r H ∧
        (∀ i, r i ∈ (first J / M i).val) ∧ Arrow L M H := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨r,H,rfl⟩ := (stabilizer_iff g).mp he
    obtain ⟨hj,hr,hH⟩ := (arrow_block_iff _ _ _ _ _ _).mp h
    exact ⟨first_injective hj,r,H,rfl,hr,hH⟩
  · rintro ⟨rfl,r,H,rfl,hr,hH⟩
    exact ⟨(arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,hr,hH⟩,block_e₁ r H⟩

end SelmerRank.CubicWeilFinite
