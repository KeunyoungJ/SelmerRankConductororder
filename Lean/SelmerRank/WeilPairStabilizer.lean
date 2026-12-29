import SelmerRank.WeilPairArrivals

/-! A finite list up to two independent scalars bounds the actual
stabilizer. Fixing a nonzero vector forces the two scalars to lie in
the central one-dimensional torus. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open Matrix MulAction
open scoped Classical

namespace SelmerRank.WeilPairStabilizer
open WeilPairAction
variable {F G N : Type} [Field F] [Group G] [Group N] {m n k d : ℕ}

theorem span_smul (A : Fin m → Mat n F) (g : Mat m F) (h : Mat n F) (c : F) :
    matrixSpanTransform A (c • g) h = c • matrixSpanTransform A g h := by
  funext i
  simp only [matrixSpanTransform,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_smul,
    ← Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul]

variable (C : Chart F N G m n k d) (a : Fin d → F) (ha : a ≠ 0)
  (hscale : ∀ g h (z : F), C.transform a (z • g) h = z • C.transform a g h)

include ha hscale in
theorem scalar_unique {x y : N} (hx : C.transform a (C.span x) (C.quad x) = a)
    (hy : C.transform a (C.span y) (C.quad y) = a)
    (z w : F) (hw : w ≠ 0) (hs : C.span x = z • C.span y)
    (ht : C.quad x = w • C.quad y) : C.project x = C.project y := by
  let t := Units.mk0 w hw
  have h₁ : C.span x = (z * w^2) • C.span (y * C.center t) := by
    rw [hs,C.span_center,smul_smul,show z*w^2 * (t:F)⁻¹^2 = z from by
      change z*w^2*w⁻¹^2 = z
      field_simp]
  have h₂ : C.quad x = C.quad (y * C.center t) := by rw [C.quad_center]; exact ht
  have h₃ : z * w^2 = 1 := by
    apply smul_left_injective F ha
    rw [h₁,h₂,hscale,C.span_center,C.quad_center,C.transform_center _ _ _ _ t.ne_zero,hy] at hx
    exact hx.trans (one_smul F a).symm
  rw [h₃,one_smul] at h₁
  rw [C.ext _ _ h₁ h₂,map_mul,C.project_center,mul_one]

include ha hscale in
theorem bound {I : Type} [Finite I] (X : I → Mat m F) (Y : I → Mat n F)
    (h : ∀ s t, s.det * t.det ^ k = 1 → C.transform a s t = a →
      ∃ i, ∃ z w : F, z ≠ 0 ∧ w ≠ 0 ∧ s = z • X i ∧ t = w • Y i) :
    letI := C.action
    Finite (stabilizer G a) ∧ Nat.card (stabilizer G a) ≤ Nat.card I := by
  let := C.action
  let x (g : stabilizer G a) := C.inverseLift g.val
  have hf (g : stabilizer G a) : C.transform a (C.span (x g)) (C.quad (x g)) = a := g.property
  choose i z w hz hw hs ht using fun g => h _ _ (C.character (x g)) (hf g)
  have hi : Function.Injective i := by
    intro g l he
    have e : C.project (x g) = C.project (x l) := by
      apply scalar_unique C a ha hscale (hf g) (hf l) (z g / z l) (w g / w l)
        (div_ne_zero (hw g) (hw l))
      · rw [hs,hs,he,smul_smul,div_mul_cancel₀ _ (hz l)]
      · rw [ht,ht,he,smul_smul,div_mul_cancel₀ _ (hw l)]
    unfold x at e
    rw [C.project_inverseLift,C.project_inverseLift] at e
    exact Subtype.ext (inv_injective e)
  exact ⟨Finite.of_injective i hi, Nat.card_le_card_of_injective i hi⟩

theorem scale_four (a : Fin 20 → F) (g : Mat 2 F) (h : Mat 4 F) (z : F) :
    (four F).transform a (z • g) h = z • (four F).transform a g h := by
  change quadricVectorTransform a (z • g) h = z • quadricVectorTransform a g h
  unfold quadricVectorTransform
  rw [span_smul]
  rfl

theorem scale_five [CharZero F] (a : Fin 50 → F) (g : Mat 5 F) (h : Mat 5 F) (z : F) :
    (five F).transform a (z • g) h = z • (five F).transform a g h := by
  change pfaffianVectorTransform a (z • g) h = z • pfaffianVectorTransform a g h
  unfold pfaffianVectorTransform
  rw [span_smul]
  rfl

theorem four_bound [CharZero F] (a : Fin 20 → F) (ha : a ≠ 0) (hd : quadricDiscriminant a ≠ 0) :
    letI := (four F).action
    Finite (stabilizer (QuadricWeilGroup.GroupFour F) a) ∧
      Nat.card (stabilizer (QuadricWeilGroup.GroupFour F) a) ≤ 64 := by
  obtain ⟨I,hI,hc,X,Y,h⟩ := QuadricStabilizer.vector_cover a hd
  have he := bound (four F) a ha (scale_four a) X Y
    (fun s t hs ht => h s t (by rwa [pow_one] at hs) ht)
  exact ⟨he.1,he.2.trans (Nat.card_eq_fintype_card.trans_le hc)⟩

theorem five_bound [CharZero F] (a : Fin 50 → F) (ha : a ≠ 0)
    (J : Fin 48 → Fin 50) (hJ : ((pfaffianTangentMatrix a).submatrix J id).det ≠ 0) :
    letI := (five F).action
    Finite (stabilizer (PfaffianWeilGroup.GroupFive F) a) ∧
      Nat.card (stabilizer (PfaffianWeilGroup.GroupFive F) a) ≤ 25 * 751 ^ 50 := by
  obtain ⟨I,hI,hc,X,Y,h⟩ := PfaffianSystem.cover a J hJ
  have he := bound (five F) a ha (scale_five a) X Y h
  exact ⟨he.1,he.2.trans (Nat.card_eq_fintype_card.trans_le hc)⟩

end SelmerRank.WeilPairStabilizer
