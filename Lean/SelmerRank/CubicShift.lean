import SelmerRank.CubicEigenframe
import SelmerRank.CubicPermutation

/-! A cyclic shift over the fixed field of the even permutations. The
three nonzero entries come from the orbit of one matrix coefficient
of an absolute fixed matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section

open Matrix Filter Module
open scoped Classical MatrixGroups Topology

namespace SelmerRank.CubicShift
open CubicPermutation CubicAdjointDescent CubicEigenframe
open CubicRational (gal)

section Matrix
variable {R : Type} [CommRing R]

def weightedShift (w : Fin 3 → R) : Mat R :=
  ∑ i, Matrix.single (rot i) i (w i)

theorem weightedShift_explicit (w : Fin 3 → R) :
    weightedShift w = !![0,0,w 2; w 0,0,0; 0,w 1,0] := by
  have h0 : rot 0 = 1 := rfl
  have h1 : rot 1 = 2 := rfl
  have h2 : rot 2 = 0 := rfl
  rw [weightedShift, Fin.sum_univ_three,h0,h1,h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem weightedShift_cube (w : Fin 3 → R) :
    weightedShift w ^ 3 = (∏ i, w i) • (1 : Mat R) := by
  rw [weightedShift_explicit,pow_succ,pow_two,Fin.prod_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three] <;> ring

end Matrix

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)

variable {a : GaloisAut K → PGL(Fin 3,AlgebraicClosure K)}
  {X : Mat (AlgebraicClosure K)} {p : Polynomial K}
variable (F : Frame a X p)

structure Shift where
  Y : Mat Ω
  t : (E F.ρ)ˣ
  fixed : ∀ s ∈ H F.ρ, adj (a s) (Y.map s.toRingHom) = Y
  cube : Y^3 = (t.val:Ω) • (1 : Mat Ω)
  move : ∀ i, Y * F.E i = F.E (rot i) * Y
  w : Fin 3 → Ωˣ
  matrix : (F.U⁻¹).val * Y * F.U.val = ∑ i, Matrix.single (rot i) i (w i:Ω)
  prod : ∏ i, (w i:Ω) = (t.val:Ω)

def block (Z : Mat Ω) (i : Fin 3) : Mat Ω := F.E (rot i) * Z * F.E i

theorem block_nonzero [CharZero K] (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) :
    ∃ Z, Fixed a Z ∧ block F Z 0 ≠ 0 := by
  by_contra! hall
  have hz : ∀ Z ∈ Submodule.span Ω {X | Fixed a X}, block F Z 0 = 0 := by
    intro Z h
    induction h using Submodule.span_induction with
    | mem x hx => exact hall x hx
    | zero => simp [block]
    | add x y _ _ hx hy =>
      rw [block,mul_add,add_mul,←block,←block,hx,hy,add_zero]
    | smul r x _ hx =>
      rw [block,mul_smul_comm,smul_mul_assoc,←block,hx,smul_zero]
  rw [fixed_span a hl ha] at hz
  let T : Mat Ω := Matrix.single (rot 0) 0 1
  have he := hz (conjMat F.U T) Submodule.mem_top
  unfold block Frame.E T at he
  rw [←adj_mk,←adj_mk,←adj_mk,←adj_prod,←adj_prod,Matrix.single_mul_single_same,
    Matrix.single_mul_single_same,one_mul,one_mul] at he
  have h := adj_injective _ (he.trans (adj_zero _).symm)
  exact (show (1:Ω) ≠ 0 from one_ne_zero)
    (by simpa using congrArg (fun A : Mat Ω => A (rot 0) 0) h)

theorem block_perm {Z : Mat Ω} (hZ : Fixed a Z) (s : Γ) (hs : s ∈ H F.ρ) (i : Fin 3) :
    adj (a s) ((block F Z i).map s.toRingHom) = block F Z (F.ρ s i) := by
  rw [block,Matrix.map_mul,Matrix.map_mul,adj_prod,adj_prod,F.E_perm,F.E_perm,hZ,
    H_apply F.ρ hs,block]

theorem block_all {Z : Mat Ω} (hZ : Fixed a Z) (hne : block F Z 0 ≠ 0)
    (s : Γ) (hr : F.ρ s = rot) (i : Fin 3) : block F Z i ≠ 0 := by
  have step (j : Fin 3) (hj : block F Z j ≠ 0) : block F Z (rot j) ≠ 0 := by
    intro he
    rw [←hr,←block_perm F hZ s (H_rot F.ρ hr)] at he
    have hz := adj_injective _ (he.trans (adj_zero _).symm)
    apply hj
    ext l m
    apply s.injective
    simpa using congrArg (fun T : Mat Ω => T l m) hz
  fin_cases i
  · exact hne
  · exact step 0 hne
  · exact step 1 (step 0 hne)

def sumBlock (Z : Mat Ω) : Mat Ω := ∑ i, block F Z i

theorem sumBlock_move (Z : Mat Ω) (i : Fin 3) :
    sumBlock F Z * F.E i = F.E (rot i) * sumBlock F Z := by
  rw [sumBlock,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [block,mul_assoc _ (F.E j),←mul_assoc (F.E (rot i)),←mul_assoc (F.E (rot i)),
    F.E_mul,F.E_mul]
  by_cases h : j = i
  · subst j; simp
  · simp [h,Ne.symm h]

theorem sumBlock_fixed (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ))
    {Z : Mat Ω} (hZ : Fixed a Z) (s : Γ) (hs : s ∈ H F.ρ) :
    adj (a s) ((sumBlock F Z).map s.toRingHom) = sumBlock F Z := by
  change (adjAction a hl ha).act s (∑ i, block F Z i) = _
  rw [(adjAction a hl ha).act_sum]
  exact (Finset.sum_congr rfl (fun i _ => block_perm F hZ s hs i)).trans
    (Equiv.sum_comp (F.ρ s) (block F Z))

def entry (Z : Mat Ω) (i : Fin 3) : Ω := conjMat F.U⁻¹ Z (rot i) i

theorem block_diagonal (Z : Mat Ω) (i : Fin 3) :
    adj (ProjGenLinGroup.mk F.U⁻¹) (block F Z i) = Matrix.single (rot i) i (entry F Z i) := by
  have e (j : Fin 3) : adj (ProjGenLinGroup.mk F.U⁻¹) (F.E j) = Matrix.single j j 1 := by
    rw [Frame.E,←adj_mk,←adj_mul,←map_mul,inv_mul_cancel,map_one,adj_one]
  rw [block,adj_prod,adj_prod,e,e,adj_mk,Matrix.single_mul_mul_single,one_mul,mul_one,entry]

theorem entry_ne_zero {Z : Mat Ω} {i : Fin 3} (hne : block F Z i ≠ 0) :
    entry F Z i ≠ 0 := by
  intro he
  apply hne
  apply adj_injective (ProjGenLinGroup.mk F.U⁻¹)
  rw [block_diagonal,he,Matrix.single_zero,adj_zero]

theorem sumBlock_matrix (Z : Mat Ω) :
    adj (ProjGenLinGroup.mk F.U⁻¹) (sumBlock F Z) = weightedShift (entry F Z) := by
  change adjLinear _ (∑ i, block F Z i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => block_diagonal F Z i

theorem sumBlock_cube (Z : Mat Ω) :
    sumBlock F Z ^ 3 = (∏ i, entry F Z i) • (1 : Mat Ω) := by
  apply adj_injective (ProjGenLinGroup.mk F.U⁻¹)
  rw [pow_succ,pow_two,adj_prod,adj_prod,sumBlock_matrix,←pow_two,←pow_succ,
    weightedShift_cube,adj_smul,adj_id]

theorem cube_scalar_fixed {Y : Mat Ω} {d : Ω} {s : Γ}
    (hY : adj (a s) (Y.map s.toRingHom) = Y) (hc : Y^3 = d • (1 : Mat Ω)) :
    s d = d := by
  have h := congrArg (fun T : Mat Ω => adj (a s) (T.map s.toRingHom)) hc
  change adj (a s) ((Y^3).map s.toRingHom) =
     adj (a s) ((d • (1 : Mat Ω)).map s.toRingHom) at h
  rw [pow_succ,pow_two,Matrix.map_mul,Matrix.map_mul,adj_prod,adj_prod,hY,←pow_two,
    ←pow_succ,hc,CubicAdjointDescent.map_smul,Matrix.map_one,adj_smul,adj_id] at h
  · simpa using congrArg (fun T : Mat Ω => T 0 0) h.symm
  · exact map_zero _
  · exact map_one _

theorem exists_shift [CharZero K] (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ))
    (s₀ : Γ) (hr : F.ρ s₀ = rot) : Nonempty (Shift F) := by
  obtain ⟨Z,hZ,hne⟩ := block_nonzero F hl ha
  have hw (i : Fin 3) : entry F Z i ≠ 0 :=
    entry_ne_zero F (block_all F hZ hne s₀ hr i)
  have hf := sumBlock_fixed F hl ha hZ
  have hc := sumBlock_cube F Z
  let t : E F.ρ := ⟨∏ i, entry F Z i,(IntermediateField.mem_fixedField_iff _ _).mpr
    (fun s hs => cube_scalar_fixed (a:=a) (hf s hs) hc)⟩
  have ht : t ≠ 0 := by
    intro he
    have hn : (∏ i, entry F Z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)
    exact hn (congrArg (fun x : E F.ρ => (x:Ω)) he)
  refine ⟨⟨sumBlock F Z,Units.mk0 t ht,hf,hc,sumBlock_move F Z,
    fun i => Units.mk0 (entry F Z i) (hw i),?_,rfl⟩⟩
  have hm := sumBlock_matrix F Z
  rw [adj_mk,conjMat,inv_inv] at hm
  exact hm

theorem stable_or_shift [CharZero K] (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) :
    CubicProjectiveDescent.StableLine a ∨ (∃ s₀, F.ρ s₀ = rot) ∧ Nonempty (Shift F) := by
  by_cases h : ∃ i, ∀ s, F.ρ s i = i
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (F.stable_of_fixed i hi)
  obtain ⟨s₀,hs₀⟩ := exists_rot F.ρ h
  exact Or.inr ⟨⟨s₀,hs₀⟩,exists_shift F hl ha s₀ hs₀⟩

end SelmerRank.CubicShift
