import SelmerRank.HigherQuadricKummer

/-! Descent of projectively fixed coordinates through the algebraic closure.
The same normalization works in both degrees. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel

variable {F : Type} [Field F] [CharZero F]
local notation "L" => AlgebraicClosure F

theorem fixed_projective_point {d : ℕ} (u : Fin d → L) (hu : u ≠ 0)
    (h : ∀ σ : GaloisAut F, ∃ c : L, c ≠ 0 ∧ σ.toRingHom ∘ u = c • u) :
    ∃ v : Fin d → F, v ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧ algebraMap F L ∘ v = a • u := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have h' (i : Fin d) : ∃ z : F, algebraMap F L z = u i / u j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨c,hc,e⟩ := h σ
    rw [map_div₀,show σ (u i) = c * u i from congrFun e i,show σ (u j) = c * u j from congrFun e j,
      mul_div_mul_left _ _ hc]
  choose v hv using h'
  refine ⟨v,?_,(u j)⁻¹,inv_ne_zero hj,?_⟩
  · intro he
    have h₀ := hv j
    rw [he,Pi.zero_apply,map_zero,div_self hj] at h₀
    exact zero_ne_one h₀
  · funext i
    rw [Function.comp_apply,hv,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem quadric_projective_descent (x : Fin 20 → F) (u : Fin 4 → L) (hu : u ≠ 0)
    (hp : HigherLocalModels.pointFour (algebraMap F L ∘ x) u)
    (h : ∀ σ : GaloisAut F, ∃ c : L, c ≠ 0 ∧ σ.toRingHom ∘ u = c • u) :
    HigherLocalModels.solubleFour x := by
  obtain ⟨v,hv,a,_,ha⟩ := fixed_projective_point u hu h
  refine ⟨v,hv,(quadric_point_map (algebraMap F L) x v).mp ?_⟩
  rw [ha]
  intro i
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,hp i,smul_zero,smul_zero]

open QuadricWeilGroup
variable {E M : Type} [Field E] [Field M]

omit [CharZero F] in
theorem quadric_lift_comp (φ : F →+* E) (ψ : E →+* M) (g : GroupFour F) :
    liftGroup ψ (liftGroup φ g) = liftGroup (ψ.comp φ) g := by
  obtain ⟨u,rfl⟩ := project_surjective g
  apply congrArg project
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    ext i j
    rfl
  · apply Units.ext
    ext i j
    rfl

omit [CharZero F] in
theorem quadric_moved_eq {g : GroupFour F} {u v z : Fin 4 → F}
    (h : MovesFour g u v) (h' : MovesFour g u z) : ∃ a : F, a ≠ 0 ∧ v = a • z := by
  have e := moves_four_mul h' (moves_four_inv h)
  rw [mul_inv_cancel] at e
  exact moves_four_one e

end SelmerRank.HigherSiegel
