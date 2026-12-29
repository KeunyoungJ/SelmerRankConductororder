import SelmerRank.CubicWeilMarked
import SelmerRank.CubicWeilFrame

/-! Marked reduction for ideal tuples of arbitrary positive length.
The two-coordinate step uses the weighted Bézout identity. No choice of
generators for the coordinate ideals is necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.HigherWeilMarked
open CubicWeilFinite (IdealUnit Ideals VecMem Maps Arrow mem_div first first_injective first_exact
  weighted_bezout pair_reduce)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section Block
variable {F : Type} [Field F]

def e₁ (F : Type) [Field F] : Fin (n+1) → F := Pi.single 0 1

def blockMat (r : Fin n → F) (G : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n+1)) (Fin (n+1)) F :=
  of (fun i => Fin.cons (e₁ F i) (Fin.cons (α:=fun _ => Fin n → F) r (fun i j => G i j) i))

theorem blockMat_det (r : Fin n → F) (G : Matrix (Fin n) (Fin n) F) :
    (blockMat r G).det = G.det := by
  rw [det_succ_column_zero,Fin.sum_univ_succ]
  simp [blockMat,e₁,Matrix.submatrix]
  rfl

def block (r : Fin n → F) (H : GL (Fin n) F) : GL (Fin (n+1)) F :=
  GeneralLinearGroup.mkOfDetNeZero (blockMat r H.val)
    (by rw [blockMat_det]; exact H.det_ne_zero)

theorem block_det (r : Fin n → F) (H : GL (Fin n) F) :
    (block r H).val.det = H.val.det := blockMat_det _ _

theorem block_mul (r s : Fin n → F) (H G : GL (Fin n) F) :
    block r H * block s G = block (s + r ᵥ* G.val) (H * G) := by
  apply Units.ext
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [block,blockMat,e₁,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

theorem block_one : block (0 : Fin n → F) 1 = 1 := by
  apply Units.ext
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [block,blockMat,e₁,Matrix.one_apply]
  exact (Fin.succ_ne_zero _).symm

theorem block_inv (r : Fin n → F) (H : GL (Fin n) F) :
    (block r H)⁻¹ = block (-(r ᵥ* (H⁻¹).val)) H⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [block_mul,neg_add_cancel,mul_inv_cancel,block_one]

theorem block_succ_succ (r : Fin n → F) (H : GL (Fin n) F) (i j : Fin n) :
    (block r H).val i.succ j.succ = H.val i j := by
  simp [block,blockMat]

theorem block_zero_succ (r : Fin n → F) (H : GL (Fin n) F) (j : Fin n) :
    (block r H).val 0 j.succ = r j := by
  simp [block,blockMat]

theorem block_succ_zero (r : Fin n → F) (H : GL (Fin n) F) (i : Fin n) :
    (block r H).val i.succ 0 = 0 := by
  simp [block,blockMat,e₁]

theorem block_zero_zero (r : Fin n → F) (H : GL (Fin n) F) :
    (block r H).val 0 0 = 1 := by
  simp [block,blockMat,e₁]

theorem block_inj {r s : Fin n → F} {H G : GL (Fin n) F} :
    block r H = block s G ↔ r = s ∧ H = G := by
  constructor
  · intro h
    constructor
    · funext i
      rw [←block_zero_succ r H,←block_zero_succ s G,h]
    · apply Units.ext
      ext i j
      rw [←block_succ_succ r H,←block_succ_succ s G,h]
  · rintro ⟨rfl,rfl⟩
    rfl

theorem block_e₁ (r : Fin n → F) (H : GL (Fin n) F) :
    (block r H).val *ᵥ e₁ F = e₁ F := by
  rw [e₁,Matrix.mulVec_single_one]
  funext i
  rfl

theorem stabilizer_iff (g : GL (Fin (n+1)) F) :
    g.val *ᵥ e₁ F = e₁ F ↔ ∃ r H, g = block r H := by
  constructor
  · intro h
    rw [e₁,Matrix.mulVec_single_one] at h
    let G := g.val.submatrix Fin.succ Fin.succ
    let r := fun i : Fin n => g.val 0 i.succ
    have he : g.val = blockMat r G := by
      ext i j
      induction j using Fin.cases with
      | zero => exact congrFun h i
      | succ j =>
        induction i using Fin.cases <;> simp [blockMat,G,r]
    have hd : G.det ≠ 0 := by rw [←blockMat_det r,←he]; exact g.det_ne_zero
    exact ⟨r,GeneralLinearGroup.mkOfDetNeZero G hd,Units.ext he⟩
  · rintro ⟨r,H,rfl⟩
    exact block_e₁ r H

theorem block_map {E : Type} [Field E] (f : F →+* E) (r : Fin n → F) (H : GL (Fin n) F) :
    GeneralLinearGroup.map f (block r H) =
      block (fun i => f (r i)) (GeneralLinearGroup.map f H) := by
  apply Units.ext
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [GeneralLinearGroup.map_apply,block,blockMat,e₁]

theorem block_val (r : Fin n → F) (H : GL (Fin n) F) :
    (block r H).val = blockMat r H.val := rfl

end Block

def split (I : IdealUnit K) (L : Ideals n K) : Ideals (n+1) K := Fin.cons I L

theorem split_zero (I : IdealUnit K) (L : Ideals n K) : split I L 0 = I := rfl

theorem split_succ (I : IdealUnit K) (L : Ideals n K) (i : Fin n) :
    split I L i.succ = L i := by rw [split,Fin.cons_succ]

theorem vecMem_e₁ (I : IdealUnit K) (L : Ideals n K) :
    VecMem (split I L) (e₁ K) ↔ (1:K) ∈ I.val := by
  constructor
  · exact fun h => h 0
  · intro h i
    refine Fin.cases h (fun j => ?_) i
    rw [e₁,Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    exact FractionalIdeal.zero_mem _

theorem maps_block_iff (I J : IdealUnit K) (L M : Ideals n K) (r : Fin n → K)
    (H : GL (Fin n) K) :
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

theorem row_comp {I : IdealUnit K} {L M : Ideals n K} {r : Fin n → K} {H : GL (Fin n) K}
    (hr : ∀ i, r i ∈ (I / L i).val) (hH : Maps L M H) (j : Fin n) :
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
theorem arrow_block_iff (I J : IdealUnit K) (L M : Ideals n K) (r : Fin n → K)
    (H : GL (Fin n) K) :
    Arrow (split I L) (split J M) (block r H) ↔
      I = J ∧ (∀ i, r i ∈ (I / M i).val) ∧ Arrow L M H := by
  rw [Arrow,block_inv,maps_block_iff,maps_block_iff]
  constructor
  · rintro ⟨⟨h₁,hr,hH⟩,h₂,_,hH'⟩
    exact ⟨Units.ext (le_antisymm h₂ h₁),hr,hH,hH'⟩
  · rintro ⟨rfl,hr,hH,hH'⟩
    refine ⟨⟨le_rfl,hr,hH⟩,le_rfl,fun i => ?_,hH'⟩
    exact ((I/L i).val : Submodule (𝓞 K) K).neg_mem (row_comp hr hH' i)

theorem marked_arrow_iff (J J' : IntegralContent K) (L M : Ideals n K) (g : GL (Fin (n+1)) K) :
    Arrow (split (first J) L) (split (first J') M) g ∧ g.val *ᵥ e₁ K = e₁ K ↔
      J = J' ∧ ∃ (r : Fin n → K) (H : GL (Fin n) K), g = block r H ∧
        (∀ i, r i ∈ (first J / M i).val) ∧ Arrow L M H := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨r,H,rfl⟩ := (stabilizer_iff g).mp he
    obtain ⟨hj,hr,hH⟩ := (arrow_block_iff _ _ _ _ _ _).mp h
    exact ⟨first_injective hj,r,H,rfl,hr,hH⟩
  · rintro ⟨rfl,r,H,rfl,hr,hH⟩
    exact ⟨(arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,hr,hH⟩,block_e₁ r H⟩

theorem lower_arrow {A : IdealUnit K} {L M : Ideals n K} {H : GL (Fin n) K}
    (h : Arrow L M H) : Arrow (split A L) (split A M) (block 0 H) :=
  (arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,fun _ => FractionalIdeal.zero_mem _,h⟩

section PairBlock
variable {F : Type} [Field F]

/-- Extend the two-coordinate operation by the identity on the remaining coordinates. -/
def pairMat (n : ℕ) (G : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  of (Fin.cons (α:=fun _ => Fin (n+2) → F) (Fin.cons (G 0 0) (Fin.cons (G 0 1) 0))
    (Fin.cons (α:=fun _ => Fin (n+2) → F) (Fin.cons (G 1 0) (Fin.cons (G 1 1) 0))
      (fun i => Fin.cons 0 (Fin.cons 0 (fun j => (1 : Matrix (Fin n) (Fin n) F) i j)))))

theorem pairMat_mul (G H : Matrix (Fin 2) (Fin 2) F) :
    pairMat n G * pairMat n H = pairMat n (G * H) := by
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [pairMat,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem pairMat_one : pairMat n (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  have hi (i : Fin n) : i.succ.succ ≠ 1 :=
    fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he)
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [pairMat,Matrix.one_apply,hi,fun i => (hi i).symm]
  exact (Fin.succ_ne_zero _).symm

def pairUp (n : ℕ) (H : GL (Fin 2) F) : GL (Fin (n+2)) F :=
  ⟨pairMat n H.val,pairMat n (H⁻¹).val,
    by rw [pairMat_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,pairMat_one],
    by rw [pairMat_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,pairMat_one]⟩

theorem pairUp_inv (H : GL (Fin 2) F) : (pairUp n H)⁻¹ = pairUp n H⁻¹ := rfl

end PairBlock

theorem maps_pair {A B I J : IdealUnit K} (L : Ideals n K) {H : GL (Fin 2) K}
    (h : Maps ![A,B] ![I,J] H) :
    Maps (split A (split B L)) (split I (split J L)) (pairUp n H) := by
  intro i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp only [pairUp,pairMat,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,split_zero,split_succ]
  · exact h 0 0
  · exact h 0 1
  · exact FractionalIdeal.zero_mem _
  · exact h 1 0
  · exact h 1 1
  · exact FractionalIdeal.zero_mem _
  · exact FractionalIdeal.zero_mem _
  · exact FractionalIdeal.zero_mem _
  · exact (Arrow.one L).1 _ _

theorem arrow_pair {A B I J : IdealUnit K} (L : Ideals n K) {H : GL (Fin 2) K}
    (h : Arrow ![A,B] ![I,J] H) :
    Arrow (split A (split B L)) (split I (split J L)) (pairUp n H) :=
  ⟨maps_pair L h.1,by rw [pairUp_inv]; exact maps_pair L h.2⟩

omit [NumberField K] in
theorem pair_col_zero (G : GL (Fin 2) K) (H : GL (Fin (n+1)) K) :
    (block 0 H * pairUp n G).val 0 0 = G.val 0 0 := by
  simp [pairUp,pairMat,block,blockMat,e₁,Matrix.mul_apply,Fin.sum_univ_succ]

omit [NumberField K] in
theorem pair_col_succ (G : GL (Fin 2) K) (H : GL (Fin (n+1)) K) (i : Fin (n+1)) :
    (block 0 H * pairUp n G).val i.succ 0 = H.val i 0 * G.val 1 0 := by
  simp [pairUp,pairMat,block,blockMat,e₁,Matrix.mul_apply,Fin.sum_univ_succ]

theorem split_tail (A : Ideals (n+1) K) : split (A 0) (fun i => A i.succ) = A := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact split_succ _ _ _

theorem nonzero_one (A : Ideals 1 K) (x : Fin 1 → K) (hx : x ≠ 0) :
    ∃ (I : IdealUnit K) (L : Ideals 0 K) (g : GL (Fin 1) K),
      Arrow A (split I L) g ∧ g.val *ᵥ e₁ K = x := by
  have hne : x 0 ≠ 0 := by
    intro he
    exact hx (by funext i; rw [Subsingleton.elim i 0]; exact he)
  obtain ⟨I,r,_,hr,hx,_,hi,_⟩ := weighted_bezout (A 0) 1 (x 0) 0 (Or.inl hne)
  rw [zero_mul,add_zero] at hr
  let g : GL (Fin 1) K := ⟨!![x 0],!![r],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply,hr],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply,mul_comm r,hr]⟩
  refine ⟨I,Fin.elim0,g,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact hx
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact hi
  · rw [e₁,Matrix.mulVec_single_one]
    funext i
    rw [Subsingleton.elim i 0]
    rfl

theorem nonzero_reduce (A : Ideals (n+1) K) (x : Fin (n+1) → K) (hx : x ≠ 0) :
    ∃ (I : IdealUnit K) (L : Ideals n K) (g : GL (Fin (n+1)) K),
      Arrow A (split I L) g ∧ g.val *ᵥ e₁ K = x := by
  induction n with
  | zero => exact nonzero_one A x hx
  | succ n ih =>
    let B : Ideals (n+1) K := fun i => A i.succ
    let y : Fin (n+1) → K := fun i => x i.succ
    have tail : ∃ (J : IdealUnit K) (L : Ideals n K) (H : GL (Fin (n+1)) K) (t : K),
        Arrow B (split J L) H ∧ ∀ i, H.val i 0 * t = y i := by
      by_cases hy : y = 0
      · refine ⟨B 0,fun i => B i.succ,1,0,?_,by simp [hy]⟩
        rw [split_tail]
        exact Arrow.one _
      obtain ⟨J,L,H,hH,hcol⟩ := ih B y hy
      rw [e₁,Matrix.mulVec_single_one] at hcol
      exact ⟨J,L,H,1,hH,fun i => by rw [mul_one]; exact congrFun hcol i⟩
    obtain ⟨J,L,H,t,hH,hy⟩ := tail
    have hne : x 0 ≠ 0 ∨ t ≠ 0 := by
      by_contra! he
      apply hx
      funext i
      induction i using Fin.cases with
      | zero => exact he.1
      | succ i => exact (hy i).symm.trans (by rw [he.2,mul_zero]; rfl)
    obtain ⟨I,J',G,hG,hx₀,ht⟩ := pair_reduce (A 0) J (x 0) t hne
    refine ⟨I,split J' L,block 0 H * pairUp n G,?_,?_⟩
    · have hl := lower_arrow (A:=A 0) hH
      have hsplit : split (A 0) B = A := split_tail A
      rw [hsplit] at hl
      exact hl.mul (arrow_pair L hG)
    · rw [e₁,Matrix.mulVec_single_one]
      funext i
      induction i using Fin.cases with
      | zero => exact (pair_col_zero G H).trans hx₀
      | succ i => exact (pair_col_succ G H i).trans (by rw [ht]; exact hy i)

/-- Reduction of every nonzero integral marked vector by a rational matrix.
No principality or primitivity assumption is needed. -/
theorem marked_reduce (A : Ideals (n+1) K) (x : Fin (n+1) → K) (hx : x ≠ 0) (hm : VecMem A x) :
    ∃ (J : IntegralContent K) (L : Ideals n K) (g : GL (Fin (n+1)) K),
      Arrow A (split (first J) L) g ∧ g.val *ᵥ e₁ K = x := by
  obtain ⟨I,L,g,hg,he⟩ := nonzero_reduce A x hx
  have hu : (1:K) ∈ I.val := (vecMem_e₁ I L).mp
    ((hg.mem_iff _).mp (by rw [he]; exact hm))
  obtain ⟨J,rfl,_⟩ := (first_exact I).mp hu
  exact ⟨J,L,g,hg,he⟩

/-- Comparison of two marked reductions is precisely a lower isomorphism
and a row shear at the same integral ideal. -/
theorem marked_compare {A B : Ideals (n+1) K} {J J' : IntegralContent K} {L M : Ideals n K}
    {g g' γ : GL (Fin (n+1)) K} (hg : Arrow A (split (first J) L) g)
    (hg' : Arrow B (split (first J') M) g') (hγ : Arrow A B γ)
    (he : γ.val *ᵥ (g'.val *ᵥ e₁ K) = g.val *ᵥ e₁ K) :
    J = J' ∧ ∃ (r : Fin n → K) (H : GL (Fin n) K), γ*g' = g*block r H ∧
      (∀ i, r i ∈ (first J / M i).val) ∧ Arrow L M H := by
  have h := hg.inv.mul (hγ.mul hg')
  have hx : (g⁻¹ * (γ*g')).val *ᵥ e₁ K = e₁ K := by
    rw [Units.val_mul,Units.val_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,
      Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec]
  obtain ⟨hj,r,H,hb,hr,hH⟩ := (marked_arrow_iff _ _ _ _ _).mp ⟨h,hx⟩
  exact ⟨hj,r,H,by rw [← hb,mul_inv_cancel_left],hr,hH⟩

end SelmerRank.HigherWeilMarked
