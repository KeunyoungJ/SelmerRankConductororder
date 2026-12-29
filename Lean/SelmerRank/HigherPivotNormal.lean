import SelmerRank.HigherLocalMinors
import SelmerRank.QuarticMattuckMass
import SelmerRank.LocalMatrixGL

/-! Reduction of an integral alternating matrix with vanishing
Pfaffians to a single pivot by integral congruence. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {R : Type} [CommRing R]

def pivotBasis (r s : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j => if i = j then 1 else
    if 2 ≤ j then (if i = 0 then r j else if i = 1 then -s j else 0) else 0

theorem pivotBasis_det (r s : Fin 5 → R) : (pivotBasis r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pivotBasis]
  intro i j h
  simp only [pivotBasis,of_apply,id_eq] at *
  split_ifs <;> first | rfl | omega

theorem pivotBasis_column (r s : Fin 5 → R) (j : Fin 5) (hj : 2 ≤ j) :
    ∀ i, pivotBasis r s i j = (if i = j then 1 else 0) + (if i = 0 then r j else 0) -
      (if i = 1 then s j else 0) := by
  intro i
  fin_cases i <;> simp [pivotBasis,hj] <;> split_ifs <;> first | omega | ring

theorem pivotBasis_apply (M : Matrix (Fin 5) (Fin 5) R) (r s : Fin 5 → R) (i j : Fin 5)
    (hi : 2 ≤ i) (hj : 2 ≤ j) :
    let B := pivotBasis r s
    (B.transpose * M * B) i j =
      M i j + r i*M 0 j - s i*M 1 j +
      r j*(M i 0 + r i*M 0 0 - s i*M 1 0) -
      s j*(M i 1 + r i*M 0 1 - s i*M 1 1) := by
  simp only [Matrix.mul_apply,transpose_apply,pivotBasis_column r s i hi,pivotBasis_column r s j hj]
  simp [add_mul,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring


theorem pivotBasis_normal (M : Matrix (Fin 5) (Fin 5) R) (a : R)
    (h : ∀ i j, M j i = -M i j) (hd : ∀ i, M i i = 0) (ha : M 0 1 = a)
    (r s : Fin 5 → R) (hr : ∀ j, M 1 j = a*r j) (hs : ∀ j, M 0 j = a*s j)
    (hp : ∀ i j, a*M i j = M 0 i*M 1 j - M 0 j*M 1 i) (hn : ∀ x, a*x = 0 → x = 0) :
    (pivotBasis r s).transpose * M * pivotBasis r s = pivotMatrix a := by
  let B := pivotBasis r s
  let N := B.transpose * M * B
  have hN : N.transpose = -N := by
    have hm : M.transpose = -M := Matrix.ext h
    simp [N,transpose_mul,hm,mul_assoc]
  have h₀ (j : Fin 5) : N 0 j = pivotMatrix a 0 j := by
    fin_cases j <;> simp [N,B,pivotBasis,pivotMatrix,Matrix.mul_apply,Fin.sum_univ_succ,hd,ha,
      hs 2,hs 3,hs 4]
  have h₁ (j : Fin 5) : N 1 j = pivotMatrix a 1 j := by
    fin_cases j <;> simp [N,B,pivotBasis,pivotMatrix,Matrix.mul_apply,Fin.sum_univ_succ,hd,h 0 1,ha,
      hr 2,hr 3,hr 4]
  have hsk : (pivotMatrix a).transpose = -pivotMatrix a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pivotMatrix]
  have hswap (i j : Fin 5) (e : N j i = pivotMatrix a j i) : N i j = pivotMatrix a i j := by
    have he := congrArg (fun M => M j i) hN
    have hf := congrArg (fun M => M j i) hsk
    exact he.trans ((congrArg Neg.neg e).trans hf.symm)
  change N = _
  ext i j
  by_cases hi : 2 ≤ i
  · by_cases hj : 2 ≤ j
    · have hz : pivotMatrix a i j = 0 := by
        fin_cases i <;> fin_cases j <;> first | rfl | simp at hi hj
      rw [hz]
      apply hn
      dsimp only [N,B]
      rw [pivotBasis_apply M r s i j hi hj,h 0 i,h 1 i,h 0 1,hd,hd,ha]
      have hx := hp i j
      rw [hs i,hs j,hr i,hr j] at hx
      rw [hs i,hs j,hr i,hr j]
      linear_combination hx
    · rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact hswap _ _ (h₀ i)
      · exact hswap _ _ (h₁ i)
  · rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact h₀ _
    · exact h₁ _


theorem pivot_permutation (M : Matrix (Fin 5) (Fin 5) R)
    (σ : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    ((σ.permMatrix R).transpose * M * σ.permMatrix R) i j = M (σ.symm i) (σ.symm j) := by
  simp [Matrix.mul_apply,Equiv.Perm.permMatrix,←σ.eq_symm_apply]

theorem normalize_pivot (M : Matrix (Fin 5) (Fin 5) (LocalIntegers v))
    (h : ∀ i j, M j i = -M i j) (hd : ∀ i, M i i = 0)
    (hp : ∀ i j k l, M i j * M k l = M i k * M j l - M i l * M j k) :
    ∃ (H : Matrix (Fin 5) (Fin 5) (LocalIntegers v)) (a : LocalIntegers v),
      IsUnit H.det ∧ H.transpose * M * H = pivotMatrix a := by
  by_cases hz : M = 0
  · exact ⟨1,0,by simp,by rw [hz]; ext i j; fin_cases i <;> fin_cases j <;> simp [pivotMatrix]⟩
  obtain ⟨⟨i,j⟩,hmax⟩ := Finite.exists_max (fun p : Fin 5 × Fin 5 =>
    localValuation v (M p.1 p.2:LocalField v))
  have ha : M i j ≠ 0 := by
    intro e
    apply hz
    apply Matrix.ext
    intro k l
    have hh := hmax (k,l)
    dsimp only at hh
    rw [e,ZeroMemClass.coe_zero,map_zero] at hh
    apply Subtype.ext
    by_contra hn
    exact ((map_ne_zero (localValuation v)).mpr hn) (le_bot_iff.mp hh)
  have hij : i ≠ j := fun e => ha (by rw [e,hd])
  let τ := Equiv.swap 0 i
  let σ : Equiv.Perm (Fin 5) := (Equiv.swap 1 (τ j)).trans τ
  have hs : σ 0 = i := by
    have h₀ : τ j ≠ 0 := fun e => hij (τ.injective ((Equiv.swap_apply_right 0 i).trans e.symm))
    simp [σ,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) h₀.symm,τ]
  have ht : σ 1 = j := by simp [σ,τ]
  let A := Equiv.Perm.permMatrix (R:=LocalIntegers v) σ.symm
  let B := A.transpose * M * A
  have he (k l : Fin 5) : B k l = M (σ k) (σ l) := pivot_permutation M σ.symm k l
  have hb (k l : Fin 5) : M i j ∣ B k l := by
    rw [he]
    apply (localResidueIdeal_order_iff_dvd v _ ha _).mp
    rw [mem_localResidueIdeal,←localNatOrder_val v _ ha]
    exact hmax (σ k,σ l)
  choose r hr using hb 1
  choose s hs' using hb 0
  refine ⟨A * pivotBasis r s,M i j,?_,?_⟩
  · rw [det_mul,pivotBasis_det,mul_one,det_permutation]
    exact (Equiv.Perm.sign σ.symm).isUnit.map (Int.castRingHom _)
  · have hmul : (A * pivotBasis r s).transpose * M * (A * pivotBasis r s) =
        (pivotBasis r s).transpose * B * pivotBasis r s := by simp only [B,transpose_mul,mul_assoc]
    rw [hmul]
    apply pivotBasis_normal B _ (fun k l => by rw [he,he,h]) (fun k => by rw [he,hd])
      (by rw [he,hs,ht]) _ _ hr hs' _ (fun x hx => (mul_eq_zero.mp hx).resolve_left ha)
    intro k l
    rw [he,he,he,he,he,hs,ht]
    exact hp _ _ _ _

end SelmerRank.HigherRecord
