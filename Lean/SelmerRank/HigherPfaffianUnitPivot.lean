import SelmerRank.HigherPfaffianNodeSoluble

/-! Normalize a nonzero residue point with unit discriminant. The three signed Pfaffians then have a nonzero Jacobian minor. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

theorem unit_pivot_quads (A : M) (hs : A.transpose = -A) (hd : ∀ i, A i i = 0)
    (hp : pfaffianFour A 0 1 2 3 = 0 ∧ pfaffianFour A 0 1 2 4 = 0 ∧ pfaffianFour A 0 1 3 4 = 0)
    (i j : N) : A 0 1 * A i j = A 0 i * A 1 j - A 0 j * A 1 i := by
  have h (r s : N) : A s r = -A r s := congrArg (fun Z => Z r s) hs
  obtain ⟨h₄,h₃,h₂⟩ := hp
  unfold pfaffianFour at h₄ h₃ h₂
  fin_cases i <;> fin_cases j <;>
    norm_num [hd,h 0 1,h 0 2,h 1 2,h 0 3,h 1 3,h 0 4,h 1 4,h 2 3,h 2 4,h 3 4] <;>
    first | solve | ring
          | solve | linear_combination h₂
          | solve | linear_combination -h₂
          | solve | linear_combination h₃
          | solve | linear_combination -h₃
          | solve | linear_combination h₄
          | solve | linear_combination -h₄

theorem unit_pivot_basis (A : M) (hs : A.transpose = -A) (hd : ∀ i, A i i = 0)
    (hp : pfaffianFour A 0 1 2 3 = 0 ∧ pfaffianFour A 0 1 2 4 = 0 ∧ pfaffianFour A 0 1 3 4 = 0)
    (ha : A 0 1 ≠ 0) :
    ∃ H : M, H.det ≠ 0 ∧ H.transpose * A * H = pivotMatrix (A 0 1) := by
  let r := fun j => A 1 j / A 0 1
  let s := fun j => A 0 j / A 0 1
  refine ⟨pivotBasis r s,by rw [pivotBasis_det]; exact one_ne_zero,?_⟩
  exact pivotBasis_normal A _ (fun i j => congrArg (fun Z => Z i j) hs) hd rfl r s
    (fun j => (mul_div_cancel₀ _ ha).symm) (fun j => (mul_div_cancel₀ _ ha).symm)
    (unit_pivot_quads A hs hd hp) (fun _ hz => (mul_eq_zero.mp hz).resolve_left ha)


theorem unit_all_pfaffians (A : Matrix N N F) (hM : A.transpose = -A) (hd : ∀ i, A i i = 0) (h : pfaffianFour A 0 1 2 3 = 0 ∧ pfaffianFour A 0 1 2 4 = 0 ∧
    pfaffianFour A 0 1 3 4 = 0 ∧ pfaffianFour A 0 2 3 4 = 0 ∧ pfaffianFour A 1 2 3 4 = 0)
    (i j k l : Fin 5) : pfaffianFour A i j k l = 0 := by
  have sorted (a b c d : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
      pfaffianFour A a b c d = 0 := by
    rcases hab.eq_or_lt with e|e
    · subst b
      rw [pfaffianFour,hd]
      ring
    rcases hbc.eq_or_lt with f|f
    · subst c
      rw [pfaffianFour,hd]
      ring
    rcases hcd.eq_or_lt with g|g
    · subst d
      rw [pfaffianFour,hd]
      ring
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    have he : (a,b,c,d) = (0,1,2,3) ∨ (a,b,c,d) = (0,1,2,4) ∨ (a,b,c,d) = (0,1,3,4) ∨
        (a,b,c,d) = (0,2,3,4) ∨ (a,b,c,d) = (1,2,3,4) := by
      simp only [Prod.mk.injEq]
      omega
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> assumption
  have last (a b c d : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
      pfaffianFour A a b c d = 0 := by
    rcases le_total c d with hcd|hcd
    · exact sorted _ _ _ _ hab hbc hcd
    rw [HigherLocalModels.swap34 A hM a b d c,neg_eq_zero]
    rcases le_total b d with hbd|hbd
    · exact sorted _ _ _ _ hab hbd hcd
    rw [HigherLocalModels.swap23 A hM a d b c,neg_eq_zero]
    rcases le_total a d with had|had
    · exact sorted _ _ _ _ had hbd hbc
    rw [HigherLocalModels.swap12 A hM d a b c,neg_eq_zero]
    exact sorted _ _ _ _ had hab hbc
  have middle (a b c d : Fin 5) (hab : a ≤ b) : pfaffianFour A a b c d = 0 := by
    rcases le_total b c with hbc|hbc
    · exact last _ _ _ _ hab hbc
    rw [HigherLocalModels.swap23 A hM a c b d,neg_eq_zero]
    rcases le_total a c with hac|hac
    · exact last _ _ _ _ hac hbc
    rw [HigherLocalModels.swap12 A hM c a b d,neg_eq_zero]
    exact last _ _ _ _ hac hab
  rcases le_total i j with hij|hij
  · exact middle _ _ _ _ hij
  rw [HigherLocalModels.swap12 A hM j i k l,neg_eq_zero]
  exact middle _ _ _ _ hij



theorem unit_pivot_normal (A : M) (h₂ : (2:F) ≠ 0) (hA : A.transpose = -A)
    (hd : ∀ i, A i i = 0) (h : ∀ i j k l, pfaffianFour A i j k l = 0) (hn : A ≠ 0) :
    ∃ (H : M) (a : F), H.det ≠ 0 ∧ a ≠ 0 ∧ H.transpose * A * H = pivotMatrix a := by
  obtain ⟨P,hP,hp⟩ := node_pivot_permutation A hn hd
  let B := P.transpose * A * P
  have hs : B.transpose = -B := by
    unfold B
    rw [transpose_mul,transpose_mul,transpose_transpose,hA,neg_mul,mul_neg,Matrix.mul_assoc]
  have hz (i : N) : B i i = 0 := by
    have he : B i i = -B i i := congrArg (fun Z => Z i i) hs
    exact (mul_eq_zero.mp (show (2:F) * B i i = 0 by linear_combination he)).resolve_left h₂
  have he := HigherLocalModels.congruence A h P
  obtain ⟨Q,hQ,hq⟩ := unit_pivot_basis B hs hz ⟨he 0 1 2 3,he 0 1 2 4,he 0 1 3 4⟩ hp
  refine ⟨P * Q, B 0 1,by rw [det_mul]; exact mul_ne_zero hP hQ,hp,?_⟩
  simpa only [B,transpose_mul,Matrix.mul_assoc] using hq


theorem unit_pivot_transform (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (u : N → F) (hu : u ≠ 0)
    (hp : pfaffianCurvePoint (pfaffianCoordinateModel x) u) (hn : pfaffianForm x u ≠ 0) :
    ∃ (G H : M) (a : F), G.det ≠ 0 ∧ H.det ≠ 0 ∧ a ≠ 0 ∧
      pfaffianCoordinateMatrices (pfaffianVectorTransform x G H) 0 = pivotMatrix a := by
  obtain ⟨G,hG,hc⟩ := node_basis u hu
  have hA := coordinate_skew x u
  have hd (i : N) : pfaffianForm x u i i = 0 := by
    have he : pfaffianForm x u i i = -pfaffianForm x u i i := congrArg (fun Z => Z i i) hA
    exact (mul_eq_zero.mp (show (2:F) * pfaffianForm x u i i = 0 by linear_combination he)).resolve_left h₂
  obtain ⟨H,a,hH,ha,he⟩ := unit_pivot_normal _ h₂ hA hd (unit_all_pfaffians _ hA hd hp) hn
  refine ⟨G,H,a,hG,hH,ha,?_⟩
  rw [←coordinate_eval,residue_form_transform h₂,mulVec_single_one,hc]
  exact he


theorem unit_field_discriminant (x : Fin 50 → F) (G H : M) :
    pfaffianDiscriminant (pfaffianVectorTransform x G H) =
      (G.det * H.det^2)^12 * pfaffianDiscriminant x := by
  let B := MvPolynomial F ℤ
  let g : B →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) id
  have hg : Function.Surjective g := fun y => ⟨MvPolynomial.X y,MvPolynomial.eval₂Hom_X' _ _ y⟩
  have he := trace_relative_all _ _ trace_relative_discriminant g hg x G H
  rw [pfaffianActionMatrix_field] at he
  simpa only [pfaffianInvariantEval,pfaffianDiscriminantPolynomial_eval] using he

theorem unit_point_form (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (u : N → F) (hu : u ≠ 0)
    (hd : pfaffianDiscriminant x ≠ 0) : pfaffianForm x u ≠ 0 := by
  intro hz
  obtain ⟨G,hg,hc⟩ := node_basis u hu
  let y := pfaffianVectorTransform x G 1
  have hy : pfaffianDiscriminant y ≠ 0 := by
    unfold y
    rw [unit_field_discriminant,det_one,one_pow,mul_one]
    exact mul_ne_zero (pow_ne_zero _ hg) hd
  have hM : pfaffianCoordinateMatrices y 0 = pivotMatrix 0 := by
    unfold y
    rw [←coordinate_eval]
    have he : pfaffianForm (pfaffianVectorTransform x G 1) (Pi.single 0 1) = pfaffianForm x u := by
      rw [residue_form_transform h₂,transpose_one,one_mul,mul_one,mulVec_single_one,hc]
    rw [he,hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pivotMatrix]
  exact hy (Ideal.mem_bot.mp (pivot_certificate (⊥:Ideal F) y 0 hM (by intro i j k; rw [zero_pow (by decide),zero_mul]; exact Ideal.zero_mem _)))


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "ι" => ValuationSubring.subtype (LocalIntegers v)

theorem unit_pivot_lift (y : Fin 50 → O) (a : k) (hM : pfaffianCoordinateMatrices (φ ∘ y) 0 = pivotMatrix a)
    (hd : pfaffianDiscriminant (φ ∘ y) ≠ 0) : HigherLocalModels.solubleFive (ι ∘ y) := by
  let z : Fin 50 → O := fun i => if i.val = 0 ∨ 10 ≤ i.val then y i else 0
  have hZ : pfaffianCoordinateMatrices z 0 = pivotMatrix (y 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z,pfaffianCoordinateMatrices,pfaffianCoordinateEntry,pivotMatrix]
  have he : φ ∘ z = φ ∘ y := by
    funext i
    by_cases hi : i.val = 0 ∨ 10 ≤ i.val
    · dsimp only [Function.comp_apply,z]
      rw [ite_eq_left hi]
    have h (i : Fin 50) (hi : ¬(i.val = 0 ∨ 10 ≤ i.val)) : φ (y i) = 0 := by
      have h₁ := congrFun (congrFun hM 0) 2
      have h₂ := congrFun (congrFun hM 0) 3
      have h₃ := congrFun (congrFun hM 0) 4
      have h₄ := congrFun (congrFun hM 1) 2
      have h₅ := congrFun (congrFun hM 1) 3
      have h₆ := congrFun (congrFun hM 1) 4
      have h₇ := congrFun (congrFun hM 2) 3
      have h₈ := congrFun (congrFun hM 2) 4
      have h₉ := congrFun (congrFun hM 3) 4
      have e : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
      · exact h₅
      · exact h₆
      · exact h₇
      · exact h₈
      · exact h₉
    dsimp only [Function.comp_apply,z]
    rw [ite_eq_right hi,map_zero]
    exact (h i hi).symm
  have hD := node_residue_unit v (pfaffianDiscriminant z) (by
    rw [pfaffianDiscriminant_map,show (fun i => φ (z i)) = _ from he]
    exact hd)
  refine pf_step v z y _ hZ hD.1 1 (by rw [hD.2]) ?_
  intro i
  rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact congrFun he i


theorem unit_lift_residue (x : Fin 50 → O) (hv : v ∉ wildPlaces K)
    (hd : IsUnit (pfaffianDiscriminant x)) (u : N → k) (hu : u ≠ 0)
    (hp : pfaffianCurvePoint (pfaffianCoordinateModel (φ ∘ x)) u) :
    HigherLocalModels.solubleFive (ι ∘ x) := by
  have h₂ := node_tame_two v hv
  have hx : pfaffianDiscriminant (φ ∘ x) ≠ 0 := by
    rw [show φ ∘ x = fun i => φ (x i) from rfl,←pfaffianDiscriminant_map]
    exact (hd.map φ).ne_zero
  obtain ⟨G,H,a,hg,hh,_,hM⟩ := unit_pivot_transform _ h₂ u hu hp
    (unit_point_form _ h₂ u hu hx)
  obtain ⟨y,he,hy⟩ := node_lift_change v x G H hg hh
  apply hy
  refine unit_pivot_lift v y a (by rw [he]; exact hM) ?_
  rw [he,unit_field_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hg (pow_ne_zero _ hh))) hx

end SelmerRank.HigherRecord
