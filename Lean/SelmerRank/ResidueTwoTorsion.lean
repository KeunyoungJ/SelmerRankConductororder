import SelmerRank.RootTestPrecision

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {F : Type} [Field F]

def shortZeroB (A : F) : WeierstrassCurve F := ⟨0,0,0,A,0⟩

theorem shortZeroB_disc (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0) :
    (shortZeroB A).Δ ≠ 0 := by
  have he : (shortZeroB A).Δ = -(2:F)^6*A^3 := by
    simp [shortZeroB,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [he]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h2)) (pow_ne_zero _ hA)

def shortZeroBRoots (A : F) := {x : F // x*(x^2+A) = 0}

theorem shortZeroB_root_nonsingular (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0)
    (x : shortZeroBRoots A) : (shortZeroB A).toAffine.Nonsingular x.val 0 := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero (shortZeroB_disc A h2 hA)).mp
  rw [Affine.equation_iff]
  have hx := x.property
  simp [shortZeroB]
  linear_combination -hx

def shortZeroB_twoTorsionMap (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0) :
    Option (shortZeroBRoots A) → {P : (shortZeroB A).toAffine.Point // P+P = 0}
  | none => ⟨0,by simp⟩
  | some x =>
    ⟨Affine.Point.some x.val 0 (shortZeroB_root_nonsingular A h2 hA x),
      Affine.Point.add_self_of_Y_eq (by simp [Affine.negY,shortZeroB])⟩

theorem shortZeroB_twoTorsionMap_bijective (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0) :
    Function.Bijective (shortZeroB_twoTorsionMap A h2 hA) := by
  constructor
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (Affine.Point.some_ne_zero _ ((congrArg Subtype.val h).symm))
    · exact False.elim (Affine.Point.some_ne_zero _ (congrArg Subtype.val h))
    · exact congrArg some (Subtype.ext (Affine.Point.some.inj (congrArg Subtype.val h)).1)
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y hxy =>
      have hy : y = 0 := by
        have he : y = (shortZeroB A).toAffine.negY x y := by
          by_contra hne
          rw [Affine.Point.add_self_of_Y_ne hne] at hP
          exact Affine.Point.some_ne_zero _ hP
        simp [Affine.negY,shortZeroB] at he
        have hh : (2:F)*y = 0 := by linear_combination he
        exact (mul_eq_zero.mp hh).resolve_left h2
      subst y
      have hroot : x*(x^2+A) = 0 := by
        have he := hxy.1
        rw [Affine.equation_iff] at he
        simp [shortZeroB] at he
        linear_combination -he
      exact ⟨some ⟨x,hroot⟩,Subtype.ext rfl⟩

def shortZeroB_twoTorsionEquiv (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0) :
    Option (shortZeroBRoots A) ≃ {P : (shortZeroB A).toAffine.Point // P+P = 0} :=
  Equiv.ofBijective _ (shortZeroB_twoTorsionMap_bijective A h2 hA)

theorem shortZeroB_roots_nonsquare (A : F) (h : ¬ ∃ y : F, y^2 = -A) :
    Nat.card (shortZeroBRoots A) = 1 := by
  let z : shortZeroBRoots A := ⟨0,by simp⟩
  let : Unique (shortZeroBRoots A) := ⟨⟨z⟩,fun x => Subtype.ext (by
    rcases mul_eq_zero.mp x.property with hh|hh
    · exact hh
    · exact (h ⟨x.val,by linear_combination hh⟩).elim)⟩
  exact Nat.card_unique

theorem shortZeroB_roots_square (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0)
    (y : F) (hy : y^2 = -A) :
    Nat.card (shortZeroBRoots A) = 3 := by
  let f : Fin 3 → shortZeroBRoots A := fun i =>
    if i = 0 then ⟨0,by simp⟩ else if i = 1 then ⟨y,by rw [hy,neg_add_cancel,mul_zero]⟩
      else ⟨-y,by rw [neg_sq,hy,neg_add_cancel,mul_zero]⟩
  have hyn : y ≠ 0 := by intro hh; rw [hh,zero_pow (by decide : 2 ≠ 0),zero_eq_neg] at hy; exact hA hy
  have hyn' : y ≠ -y := by
    intro hh
    have h := show (2:F)*y = 0 by linear_combination hh
    exact hyn ((mul_eq_zero.mp h).resolve_left h2)
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg (fun a : shortZeroBRoots A => a.val) h
    fin_cases i <;> fin_cases j <;> simp [f] at he ⊢
    all_goals first | exact hyn he | exact hyn he.symm | exact hyn' he | exact hyn' he.symm
  have hs : Function.Surjective f := by
    intro x
    rcases mul_eq_zero.mp x.property with hx|hx
    · refine ⟨0,Subtype.ext ?_⟩
      simpa [f] using hx.symm
    · have hh : x.val^2 = y^2 := by rw [hy]; linear_combination hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hx'|hx'
      · exact ⟨1,Subtype.ext (by simpa [f] using hx'.symm)⟩
      · exact ⟨2,Subtype.ext (by simpa [f] using hx'.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_fin]

theorem shortZeroB_twoTorsion_card (A : F) (h2 : (2:F) ≠ 0) (hA : A ≠ 0) :
    Nat.card {P : (shortZeroB A).toAffine.Point // P+P = 0} =
      if ∃ y : F, y^2 = -A then 4 else 2 := by
  rw [← Nat.card_congr (shortZeroB_twoTorsionEquiv A h2 hA)]
  by_cases hs : ∃ y : F, y^2 = -A
  · obtain ⟨y,hy⟩ := hs
    have h := shortZeroB_roots_square A h2 hA y hy
    let := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
    let := Fintype.ofFinite (shortZeroBRoots A)
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,h,ite_eq_left ⟨y,hy⟩]
  · have h := shortZeroB_roots_nonsquare A hs
    let := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
    let := Fintype.ofFinite (shortZeroBRoots A)
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,h,ite_eq_right hs]

end SelmerRank
