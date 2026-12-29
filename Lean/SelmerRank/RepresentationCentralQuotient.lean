import SelmerRank.RepresentationEulerFactors
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.GroupTheory.Index

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

theorem generalLinearScalar_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F) := by
  intro u t h
  apply Units.ext
  let i : Fin n := ⟨0,hn⟩
  have he := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) F => (g:Matrix (Fin n) (Fin n) F) i i) h
  simpa [Matrix.GeneralLinearGroup.coe_scalar] using he

def matrixDetPair (a b k : ℕ) : Matrix.GeneralLinearGroup (Fin a) F × Matrix.GeneralLinearGroup (Fin b) F →* Fˣ where
  toFun g := (GeneralLinearGroup.det g.1)^k * GeneralLinearGroup.det g.2
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_pow]
    ac_rfl

theorem matrixDetPair_surjective (a b k : ℕ) (hb : 0 < b) :
    Function.Surjective (matrixDetPair (F:=F) a b k) := by
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  intro u
  obtain ⟨g,hg⟩ := GeneralLinearGroup.det_surjective (n:=Fin b) (R:=F) u
  exact ⟨(1,g),by simp [matrixDetPair,hg]⟩

def matrixScalarPair (a b : ℕ) (r s : ℤ) : Fˣ →* Matrix.GeneralLinearGroup (Fin a) F × Matrix.GeneralLinearGroup (Fin b) F where
  toFun t := (GeneralLinearGroup.scalar (Fin a) (t^r),GeneralLinearGroup.scalar (Fin b) (t^s))
  map_one' := by simp
  map_mul' t u := by simp [mul_zpow]

theorem matrixScalarPair_mem_ker (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (t : Fˣ) :
    matrixScalarPair (F:=F) a b r s t ∈ (matrixDetPair (F:=F) a b k).ker := by
  change (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin a) (t^r)))^k *
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin b) (t^s)) = 1
  rw [GeneralLinearGroup.det_scalar,GeneralLinearGroup.det_scalar,Fintype.card_fin,Fintype.card_fin,
    ← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,← zpow_mul,← zpow_add]
  rw [show r*((a:ℤ)*k)+s*(b:ℤ)=0 by linear_combination hdet,zpow_zero]

/-- The central multiplicative torus in the determinant-constrained
matrix group. The exponents (-2,1) and (1,-2) give levels 4 and 5. -/
def matrixCentralTorus (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) :
    Fˣ →* (matrixDetPair (F:=F) a b k).ker :=
  (matrixScalarPair a b r s).codRestrict _ (matrixScalarPair_mem_ker a b k r s hdet)

theorem matrixCentralTorus_injective (a b k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (h : r=1 ∨ s=1) :
    Function.Injective (matrixCentralTorus (F:=F) a b k r s hdet) := by
  intro t u he
  rcases h with hr|hs
  · have hh := congrArg (fun g : (matrixDetPair (F:=F) a b k).ker => g.val.1) he
    apply generalLinearScalar_injective a ha
    simpa [matrixCentralTorus,matrixScalarPair,hr] using hh
  · have hh := congrArg (fun g : (matrixDetPair (F:=F) a b k).ker => g.val.2) he
    apply generalLinearScalar_injective b hb
    simpa [matrixCentralTorus,matrixScalarPair,hs] using hh

theorem matrixCentralTorus_le_center (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) :
    (matrixCentralTorus (F:=F) a b k r s hdet).range ≤
      Subgroup.center (matrixDetPair (F:=F) a b k).ker := by
  rintro _ ⟨t,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Prod.ext
  · exact (GeneralLinearGroup.scalar_commute (t^r) g.val.1).symm
  · exact (GeneralLinearGroup.scalar_commute (t^s) g.val.2).symm

instance matrixCentralTorus_normal (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) :
    (matrixCentralTorus (F:=F) a b k r s hdet).range.Normal :=
  Subgroup.normal_of_le_center (matrixCentralTorus_le_center a b k r s hdet)

abbrev matrixCentralQuotient (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) :=
  (matrixDetPair (F:=F) a b k).ker ⧸ (matrixCentralTorus (F:=F) a b k r s hdet).range

variable [Finite F]

/-- Cardinal of the matrix quotient in the four- and five-covering
representations. Both determinant constraint and central torus remove
one copy of the unit-group cardinal. -/
theorem matrixCentralQuotient_card (a b k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (h : r=1 ∨ s=1) :
    Nat.card (matrixCentralQuotient (F:=F) a b k r s hdet) =
      Nat.card (SL(a,F))*Nat.card (SL(b,F)) := by
  let : Fintype F := Fintype.ofFinite F
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let U := Nat.card Fˣ
  have hU : 0 < U := Nat.card_pos
  have hdetcard := Subgroup.card_ker_mul_card_of_surjective
    (matrixDetPair_surjective (F:=F) a b k hb)
  have hcenter : Nat.card (matrixCentralTorus (F:=F) a b k r s hdet).range = U :=
    (Nat.card_congr (Equiv.ofInjective _
      (matrixCentralTorus_injective (F:=F) a b k ha hb r s hdet h))).symm
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (matrixCentralTorus (F:=F) a b k r s hdet).range
  rw [hcenter] at hquot
  have hSL₁ := Matrix.card_SL_mul_card_units (n:=Fin a) (R:=F)
  have hSL₂ := Matrix.card_SL_mul_card_units (n:=Fin b) (R:=F)
  rw [Nat.card_prod,← hSL₁,← hSL₂,hquot] at hdetcard
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hU hU)
  calc
    _ = (Nat.card (matrixCentralQuotient (F:=F) a b k r s hdet)*U)*U := by ring
    _ = (Nat.card (SL(a,F))*U)*(Nat.card (SL(b,F))*U) := hdetcard
    _ = _ := by ring

abbrev levelFourMatrixGroup := matrixCentralQuotient (F:=F) 2 4 1 (-2) 1 (by decide)
abbrev levelFiveMatrixGroup := matrixCentralQuotient (F:=F) 5 5 2 1 (-2) (by decide)

theorem levelFourMatrixGroup_card :
    Nat.card (levelFourMatrixGroup (F:=F)) = Nat.card (SL(2,F))*Nat.card (SL(4,F)) :=
  matrixCentralQuotient_card 2 4 1 (by decide) (by decide) (-2) 1 (by decide) (Or.inr rfl)

theorem levelFiveMatrixGroup_card :
    Nat.card (levelFiveMatrixGroup (F:=F)) = Nat.card (SL(5,F))^2 := by
  rw [pow_two]
  exact matrixCentralQuotient_card 5 5 2 (by decide) (by decide) 1 (-2) (by decide) (Or.inl rfl)

theorem projectiveLinear_card (n : ℕ) (hn : 0 < n) :
    Nat.card (PGL(n,F)) = Nat.card (SL(n,F)) := by
  let : Fintype F := Fintype.ofFinite F
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hcenter : Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)) = Nat.card Fˣ := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact (Nat.card_congr (Equiv.ofInjective _ (generalLinearScalar_injective (F:=F) n hn))).symm
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F))
  rw [hcenter,← Matrix.card_SL_mul_card_units] at hquot
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hquot).symm

end SelmerRank
