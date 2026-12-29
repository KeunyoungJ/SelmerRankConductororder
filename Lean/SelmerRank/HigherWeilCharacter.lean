import SelmerRank.RepresentationCentralQuotient
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Nonnegative real characters of the two special linear factors are
trivial. The argument also applies in arbitrary rank at least two. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Classical MatrixGroups NNReal

namespace SelmerRank.HigherWeilCharacter
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
local notation "T" => SpecialLinearGroup.transvection
local notation "D" => SpecialLinearGroup.diag2n

theorem nonzero {G : Type} [Group G] (χ : G →* ℝ≥0) (g : G) : χ g ≠ 0 :=
  ((Group.isUnit g).map χ).ne_zero

theorem twist [CharZero F] {i j : ι} (h : i ≠ j) (c : F) :
    D h 2 (by norm_num : (2:F) ≠ 0) * T h (c/3) =
      T h (c+c/3) * D h 2 (by norm_num) := by
  apply Subtype.ext
  ext u v
  simp only [SpecialLinearGroup.coe_mul,SpecialLinearGroup.diag2n_coe,
    SpecialLinearGroup.transvection_coe,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
  by_cases huv : u = v
  · subst v
    simp only [ite_true,mul_comm]
    by_cases hu : u = i
    · subst u
      simp [h.symm]
    simp [hu,Ne.symm hu]
  by_cases hu : u = i
  · subst u
    by_cases hv : v = j
    · subst v
      simp [h,h.symm]
      ring
    simp [huv,Ne.symm hv]
  simp [huv,Ne.symm hu]

theorem transvection_character [CharZero F] (χ : SpecialLinearGroup ι F →* ℝ≥0)
    {i j : ι} (h : i ≠ j) (c : F) : χ (T h c) = 1 := by
  have he := congrArg χ (twist h c)
  rw [SpecialLinearGroup.transvection_add,map_mul,map_mul,map_mul,mul_comm (χ (D h 2 _)),
    mul_assoc] at he
  exact (mul_left_cancel₀ (mul_ne_zero (nonzero χ _) (nonzero χ _))
    (show (χ (T h (c/3)) * χ (D h 2 (by norm_num))) * χ (T h c) =
      _ * 1 by rw [mul_one,mul_comm,← he])).trans rfl

def swap {i j : ι} (h : i ≠ j) : SpecialLinearGroup ι F :=
  T h 1 * T h.symm (-1) * T h 1

theorem swap_entry {i j : ι} (h : i ≠ j) (u v : ι) :
    (swap (F:=F) h).val u v =
      if v = i then (if u = j then -1 else 0)
      else if v = j then (if u = i then 1 else 0)
      else if u = v then 1 else 0 := by
  change (Matrix.transvection i j (1:F) * Matrix.transvection j i (-1:F) *
    Matrix.transvection i j (1:F)) u v = _
  by_cases hv : v = i
  · subst v
    rw [mul_transvection_apply_of_ne _ _ _ _ h,mul_transvection_apply_same]
    simp [Matrix.transvection,Matrix.one_apply,Matrix.single_apply,h.symm,eq_comm]
    split <;> simp
  by_cases hv' : v = j
  · subst v
    rw [mul_transvection_apply_same,mul_transvection_apply_of_ne _ _ _ _ h.symm,
      mul_transvection_apply_same]
    simp [Matrix.transvection,Matrix.one_apply,Matrix.single_apply,h.symm]
    by_cases hu : u = i <;> simp [hu,eq_comm]
  rw [mul_transvection_apply_of_ne _ _ _ _ hv',mul_transvection_apply_of_ne _ _ _ _ hv]
  simp [hv,hv',Ne.symm hv',Matrix.transvection,Matrix.one_apply]

theorem sandwich {i j : ι} (h : i ≠ j) {a : F} (ha : a ≠ 0) :
    D h a ha * swap h * D h a ha = swap h := by
  apply Subtype.ext
  ext u v
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.diag2n_coe,
    Matrix.mul_diagonal,Matrix.diagonal_mul,swap_entry]
  by_cases hv : v = i
  · subst v
    by_cases hu : u = j
    · subst u
      simp [h.symm,ha]
    simp [hu]
  by_cases hv' : v = j
  · subst v
    by_cases hu : u = i
    · subst u
      simp [h.symm,ha]
    simp [hu,h.symm]
  by_cases hu : u = v
  · subst u
    simp [hv,hv']
  simp [hv,hv',hu]

theorem diagonal_character (χ : SpecialLinearGroup ι F →* ℝ≥0)
    {i j : ι} (h : i ≠ j) {a : F} (ha : a ≠ 0) : χ (D h a ha) = 1 := by
  have he := congrArg χ (sandwich h ha)
  rw [map_mul,map_mul,mul_comm (χ (D h a ha)),mul_assoc,←pow_two] at he
  apply (pow_eq_one_iff_of_nonneg (by positivity) (by decide : 2 ≠ 0)).mp
  exact mul_left_cancel₀ (nonzero χ (swap h)) (he.trans (mul_one _).symm)

theorem trivial [CharZero F] [Nontrivial ι] (χ : SpecialLinearGroup ι F →* ℝ≥0)
    (g : SpecialLinearGroup ι F) : χ g = 1 := by
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun x => χ x = 1) g ?_ ?_ ?_
  · exact fun _ _ h _ ha => diagonal_character χ h ha
  · exact fun _ _ h c => transvection_character χ h c
  · intro a b ha hb
    rw [map_mul,ha,hb,one_mul]

section Pair

variable [CharZero F] {a b k : ℕ} [Nontrivial (Fin a)] [Nontrivial (Fin b)]

theorem kernel (χ : (matrixDetPair (F:=F) a b k).ker →* ℝ≥0)
    (g : (matrixDetPair (F:=F) a b k).ker) (hx : GeneralLinearGroup.det g.val.1 = 1) :
    χ g = 1 := by
  have hy : GeneralLinearGroup.det g.val.2 = 1 := by
    have hh : (GeneralLinearGroup.det g.val.1)^k * GeneralLinearGroup.det g.val.2 = 1 := g.property
    rwa [hx,one_pow,one_mul] at hh
  let e : SL(a,F) × SL(b,F) →* (matrixDetPair (F:=F) a b k).ker :=
    (SpecialLinearGroup.toGL.prodMap SpecialLinearGroup.toGL).codRestrict _ (fun p => by
      change (GeneralLinearGroup.det (SpecialLinearGroup.toGL p.1))^k *
        GeneralLinearGroup.det (SpecialLinearGroup.toGL p.2) = 1
      rw [SpecialLinearGroup.coeToGL_det,SpecialLinearGroup.coeToGL_det,one_pow,one_mul])
  obtain ⟨x,hx'⟩ := (show g.val.1 ∈ (SpecialLinearGroup.toGL : SL(a,F) →* GL (Fin a) F).range by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hx)
  obtain ⟨y,hy'⟩ := (show g.val.2 ∈ (SpecialLinearGroup.toGL : SL(b,F) →* GL (Fin b) F).range by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hy)
  have he : g = e (x,y) := Subtype.ext (Prod.ext hx'.symm hy'.symm)
  have h₁ : χ (e (x,1)) = 1 := trivial ((χ.comp e).comp (MonoidHom.inl _ _)) x
  have h₂ : χ (e (1,y)) = 1 := trivial ((χ.comp e).comp (MonoidHom.inr _ _)) y
  rw [he,show (x,y) = (x,1) * (1,y) by simp,map_mul,map_mul,h₁,h₂,one_mul]

theorem quotient {r s : ℤ} {h : (a:ℤ)*k*r+(b:ℤ)*s=0}
    (χ : matrixCentralQuotient (F:=F) a b k r s h →* ℝ≥0)
    (n : ℕ) (hn : n ≠ 0)
    (hd : ∀ g : (matrixDetPair (F:=F) a b k).ker, ∃ t : Fˣ,
      GeneralLinearGroup.det (matrixCentralTorus a b k r s h t).val.1 =
        GeneralLinearGroup.det g.val.1 ^ n)
    (x : matrixCentralQuotient (F:=F) a b k r s h) : χ x = 1 := by
  let p := QuotientGroup.mk' (matrixCentralTorus (F:=F) a b k r s h).range
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨t,ht⟩ := hd g
  let z := matrixCentralTorus a b k r s h t
  have hz : p z = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [show p = _ from rfl,QuotientGroup.ker_mk']
    exact ⟨t,rfl⟩
  have he : GeneralLinearGroup.det (g^n * z⁻¹).val.1 = 1 := by
    change GeneralLinearGroup.det (g.val.1^n * z.val.1⁻¹) = 1
    rw [map_mul,map_pow,map_inv,show GeneralLinearGroup.det z.val.1 = _ from ht,mul_inv_cancel]
  have hc : χ (p (g^n * z⁻¹)) = 1 := kernel (χ.comp p) _ he
  rw [map_mul,map_pow,map_inv,hz,inv_one,mul_one,map_pow] at hc
  exact (pow_eq_one_iff_of_nonneg (by positivity) hn).mp hc

end Pair

end SelmerRank.HigherWeilCharacter
