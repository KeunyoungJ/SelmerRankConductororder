import SelmerRank.WeilPairAction
import SelmerRank.MatrixSpanLocalIntegral

/-! Determinant correction after an integral change with no increase
in discriminant order. The existence of such a change is explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3800
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherWeilCorrection
open WeilPairAction

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {N G : Type} [Group N] [Group G] {m n k d : ℕ}

local instance localCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem inverse_integral (x y ξ : LocalField v) (hx : x ≠ 0) (hy : y = ξ ^ 12 * x)
    (hle : localValuation v x ≤ localValuation v y) :
    localValuation v ξ⁻¹ ≤ 1 := by
  rw [hy,map_mul,map_pow] at hle
  have h : 1 ≤ (localValuation v ξ)^12 := by
    apply le_of_mul_le_mul_right _ (zero_lt_iff.mpr ((localValuation v).ne_zero_iff.mpr hx))
    rw [one_mul]
    exact hle
  rw [map_inv₀]
  apply inv_le_one_of_one_le₀
  by_contra! hz
  exact (not_lt.mpr h) (pow_lt_one₀ zero_le hz (by decide))

def first (j : Fin m) (a : LocalField v) : Mat m (LocalField v) :=
  diagonal (fun i => if i = j then a else 1)

theorem first_det (j : Fin m) (a : LocalField v) : (first v j a).det = a := by
  simp [first]

theorem first_integral (j : Fin m) (a : LocalField v) (ha : localValuation v a ≤ 1) :
    ∀ i l, localValuation v (first v j a i l) ≤ 1 := by
  intro i l
  simp only [first,diagonal_apply]
  split_ifs <;> simp [ha]

theorem one_integral (n : ℕ) :
    ∀ i l, localValuation v ((1 : Mat n (LocalField v)) i l) ≤ 1 := by
  intro i l
  rw [Matrix.one_apply]
  split_ifs <;> simp

variable (C : Chart (LocalField v) N G m n k d)

/-- A change of matrices with arbitrary nonzero determinant character,
integral output and discriminant order at most the input order. -/
def IntegralChange (Δ : (Fin d → LocalField v) → LocalField v)
    (x : Fin d → LocalField v) : Prop :=
  ∃ g : Mat m (LocalField v), ∃ h : Mat n (LocalField v), g.det ≠ 0 ∧ h.det ≠ 0 ∧
    localVectorIntegral v (C.transform x g h) ∧
    localValuation v (Δ x) ≤ localValuation v (Δ (C.transform x g h))

theorem corrected (x : Fin d → LocalField v) (g : Mat m (LocalField v)) (h : Mat n (LocalField v))
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (j : Fin m) :
    ∃ q : G, C.act q x = C.transform (C.transform x g h) (first v j (g.det*h.det^k)⁻¹) 1 := by
  let A := first v j (g.det*h.det^k)⁻¹
  have he : (g*A).det*h.det^k = 1 := by
    rw [Matrix.det_mul,mul_right_comm,show A.det = _ from first_det v j _,mul_inv_cancel₀]
    exact mul_ne_zero hg (pow_ne_zero _ hh)
  obtain ⟨y,hy,hz⟩ := C.lift (g*A) h he
  exact ⟨(C.project y)⁻¹,by rw [C.act_project,hy,hz,C.transform_mul,mul_one]⟩

theorem arrival (Δ : (Fin d → LocalField v) → LocalField v)
    (hΔ : ∀ x g h, g.det ≠ 0 → h.det ≠ 0 →
      Δ (C.transform x g h) = (g.det*h.det^k)^12 * Δ x)
    (hi : ∀ y, localVectorIntegral v y → ∀ j a, localValuation v a ≤ 1 →
      localVectorIntegral v (C.transform y (first v j a) 1))
    (x : Fin d → LocalField v) (hx : Δ x ≠ 0) (hchange : IntegralChange v C Δ x) :
    ∃ q : G, localVectorIntegral v (C.act q x) := by
  obtain ⟨g,h,hg,hh,hy,hle⟩ := hchange
  have ha := inverse_integral v _ _ _ hx (hΔ x g h hg hh) hle
  obtain ⟨q,hq⟩ := corrected v C x g h hg hh ⟨0,C.pos⟩
  exact ⟨q,by rw [hq]; exact hi _ hy _ _ ha⟩

theorem arrival_four (x : Fin 20 → LocalField v) (hx : quadricDiscriminant x ≠ 0)
    (hchange : IntegralChange v (four (LocalField v)) quadricDiscriminant x) :
    ∃ q : QuadricWeilGroup.GroupFour (LocalField v),
      localVectorIntegral v ((four (LocalField v)).act q x) := by
  refine arrival v _ _ ?_ ?_ x hx hchange
  · intro y g h hg _
    rw [pow_one]
    exact quadricVectorTransform_relative_discriminant y g h hg
  · intro y hy j a ha i
    exact matrixSpanTransform_localIntegral v _ _ _ (quadricTensor_localIntegral v y hy)
      (first_integral v j a ha) (one_integral v 4) _ _ _

theorem arrival_five (hInv : FisherPfaffianRelativeInvariantInput)
    (x : Fin 50 → LocalField v) (hx : pfaffianDiscriminant x ≠ 0)
    (hchange : IntegralChange v (five (LocalField v)) pfaffianDiscriminant x) :
    ∃ q : PfaffianWeilGroup.GroupFive (LocalField v),
      localVectorIntegral v ((five (LocalField v)).act q x) := by
  refine arrival v _ _ ?_ ?_ x hx hchange
  · exact hInv (LocalField v)
  · intro y hy j a ha i
    exact matrixSpanTransform_localIntegral v _ _ _ (pfaffianTensor_localIntegral v y hy)
      (first_integral v j a ha) (one_integral v 5) _ _ _

end SelmerRank.HigherWeilCorrection
