import SelmerRank.HigherArchRing

/-! Equality of two central-quotient lifts with a nonzero common
pivot is polynomial in their entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {F N G : Type} [Field F] [Group N] [Group G] {m n k d : ℕ}

def PivotEq {R : Type} [CommRing R] (i : Fin n)
    (A A' : Mat m R) (B B' : Mat n R) :=
  B i i ^ 2 • A = B' i i ^ 2 • A' ∧ B' i i • B = B i i • B'

theorem pivot_eq (C : Chart F N G m n k d) (i : Fin n) (x y : N)
    (hx : C.quad x i i ≠ 0) (hy : C.quad y i i ≠ 0) :
    C.project x = C.project y ↔ PivotEq i (C.span x) (C.span y) (C.quad x) (C.quad y) := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := C.fiber h
    rw [PivotEq,C.span_center,C.quad_center,Matrix.smul_apply,smul_eq_mul,
      smul_smul,smul_smul,mul_pow,
      inv_pow,mul_assoc,mul_comm (C.quad y i i ^ 2),
      mul_inv_cancel_left₀ (pow_ne_zero _ t.ne_zero),mul_comm (C.quad y i i)]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    let t := Units.mk0 (C.quad x i i / C.quad y i i) (div_ne_zero hx hy)
    have h : x = y * C.center t := by
      apply C.ext
      · rw [C.span_center]
        change _ = (C.quad x i i / C.quad y i i)⁻¹ ^ 2 • _
        rw [inv_div,div_pow,div_eq_mul_inv,mul_comm,←smul_smul,←h₁,
          smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hx),one_smul]
      · rw [C.quad_center]
        change _ = (C.quad x i i / C.quad y i i) • _
        rw [div_eq_mul_inv,mul_comm,←smul_smul,←h₂,smul_smul,inv_mul_cancel₀ hy,one_smul]
    rw [h,map_mul,C.project_center,mul_one]


variable {K : Type} [Field K] [NumberField K]

abbrev LiftPair (K : Type) [Field K] [NumberField K] (m n : ℕ) :=
  Mat m (mixedSpace K) × Mat n (mixedSpace K)

def PivotValid (k : ℕ) (i : Fin n) (a : LiftPair K m n) :=
  a.1.det * a.2.det ^ k = 1 ∧
    (∀ v : InfinitePlace K, ∀ j l, ‖archEval v (a.1 j l)‖ ≤ 2) ∧
    (∀ v : InfinitePlace K, ∀ j l, ‖archEval v (a.2 j l)‖ ≤ 2) ∧
    (∀ v : InfinitePlace K, 1/2 ≤ ‖archEval v (a.2 i i)‖)

def samePivot (i : Fin n) (a b : LiftPair K m n) :=
  PivotEq i a.1 b.1 a.2 b.2

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : Matrix (Fin m) (Fin m) (RealEntries K E))
    (B : Matrix (Fin n) (Fin n) (RealEntries K E))

theorem valid_region (k : ℕ) (i : Fin n) :
    RealExpRegion E (fun z => PivotValid k i (A.map (entryValue z), B.map (entryValue z))) :=
  (character_region A B k).and ((bounded_region A).and ((bounded_region B).and (pivot_region B i)))

theorem same_pivot_region (i : Fin n)
    (A' : Matrix (Fin m) (Fin m) (RealEntries K E))
    (B' : Matrix (Fin n) (Fin n) (RealEntries K E)) :
    RealExpRegion E (fun z => samePivot i (A.map (entryValue z), B.map (entryValue z))
      (A'.map (entryValue z), B'.map (entryValue z))) := by
  have h := (matrix_eq_region (B i i ^ 2 • A) (B' i i ^ 2 • A')).and
    (matrix_eq_region (B' i i • B) (B i i • B'))
  have he (z : E) (f : RealEntries K E) {s : ℕ} (a : Mat s (RealEntries K E)) :
      (f • a).map (entryValue z) = entryValue z f • a.map (entryValue z) := by
    apply Matrix.ext
    intro j l
    exact map_mul (entryValue z) f (a j l)
  simp_rw [he,map_pow] at h
  exact h

end SelmerRank.HigherSiegel
