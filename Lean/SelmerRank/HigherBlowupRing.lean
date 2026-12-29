import SelmerRank.HigherBlowupIncidence

/-! Identifying the chart rings inside the common function field.
The first incidence coordinates are the two line directions and the
second ones are ratios of their differences. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open AlgebraicGeometry MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
variable {n : ℕ} (p : Pivot n)

def chartVariables (p : Pivot n) : Fin n → FunctionField n :=
  fun a => chartValue (.inl p) (X a)

theorem chart_variables_down : p.down (chartVariables p) = genericX n := by
  funext a
  rw [genericX_ratio (.inl p) a]
  simp only [chartFrame,Pivot.finiteFrame,chartVariables,Pivot.down,Pivot.w,Pivot.e,
    map_mul,map_add,map_sub,map_one,apply_ite (chartValue (.inl p)),map_zero,div_one]

theorem chart_variables_scale : p.scale (chartVariables p) ≠ 0 := by
  have h : p.scale (X : Fin n → BaseRing n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero _))
      (pow_ne_zero _ (sub_ne_zero.mpr (fun he => by
        have h' := congrArg (eval (fun _ => (0:ℚ))) he
        simp at h')))) (X_ne_zero _)
  simpa only [Pivot.scale,chartVariables,map_pow,map_sub,map_one,map_mul] using
    (map_ne_zero_iff _ (chartValue_injective (.inl p))).mpr h

theorem chart_variables_inverse : chartVariables p = p.inverse (genericX n) := by
  rw [← chart_variables_down p,pivot_inverse_down p _ (chart_variables_scale p)]

def firstDirections (p : Pivot n) (x : Fin n → FunctionField n) (a : Fin n) :
    FunctionField n := (x a - 1)/(x p.i - 1) - x a / x p.i

theorem first_directions_eq (a : Fin n) :
    firstDirections p (genericX n) a = chartVariables p p.j * p.e (chartVariables p) a := by
  rw [← chart_variables_down p]
  let t := chartVariables p
  have h := chart_variables_scale p
  have hi : t p.i ≠ 0 := fun he => h (by simp [Pivot.scale,t] at he ⊢; simp [he])
  have ho : t p.i - 1 ≠ 0 := fun he => h (by simp [Pivot.scale,t] at he ⊢; simp [he])
  have hs : p.down t p.i = t p.i := by simp [Pivot.down,Pivot.w]
  change firstDirections p (p.down t) a = _
  rw [firstDirections,hs,Pivot.down_sub_one,Pivot.down]
  field_simp
  simp only [Pivot.w,Pivot.u,t]
  ring


def secondRing (p : Pivot n) : Subalgebra ℚ (FunctionField n) :=
  Algebra.adjoin ℚ ({genericX n p.i,firstDirections p (genericX n) p.j} ∪
    Set.range (fun a => firstDirections p (genericX n) a / firstDirections p (genericX n) p.j))

theorem second_ring_variables (a : Fin n) : chartVariables p a ∈ secondRing p := by
  have hi : chartVariables p p.i = genericX n p.i := by
    rw [← chart_variables_down p]
    simp [Pivot.down,Pivot.w]
  have hj : firstDirections p (genericX n) p.j = chartVariables p p.j := by
    rw [first_directions_eq,Pivot.e_j,mul_one]
  by_cases ha : a = p.i
  · rw [ha,hi]
    exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  by_cases hb : a = p.j
  · rw [hb,← hj]
    exact Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  have hn : chartVariables p p.j ≠ 0 := fun he => chart_variables_scale p (by simp [Pivot.scale,he])
  have he : chartVariables p a =
      firstDirections p (genericX n) a / firstDirections p (genericX n) p.j := by
    rw [first_directions_eq,hj,Pivot.e,ite_eq_right ha,ite_eq_right hb]
    exact (eq_div_iff hn).mpr (mul_comm _ _)
  rw [he]
  exact Algebra.subset_adjoin (Or.inr ⟨a,rfl⟩)

theorem chart_image_mem (f : BaseRing n) : chartValue (.inl p) f ∈ secondRing p := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have he : (chartValue (.inl p)).comp C = algebraMap ℚ (FunctionField n) :=
      RingHom.ext_rat _ _
    exact DFunLike.congr_fun he a |>.symm ▸ (secondRing p).algebraMap_mem a
  | add f g hf hg =>
    rw [map_add]
    exact (secondRing p).add_mem hf hg
  | mul_X f a hf =>
    rw [map_mul]
    exact (secondRing p).mul_mem hf (second_ring_variables p a)


theorem second_ring_eq : (secondRing p : Set (FunctionField n)) = Set.range (chartValue (.inl p)) := by
  let ρ := chartValue (.inl p)
  let A : Subalgebra ℚ (FunctionField n) := {
    ρ.range with
    algebraMap_mem' := fun r => ⟨C r,DFunLike.congr_fun
      (show ρ.comp C = algebraMap ℚ _ from RingHom.ext_rat _ _) r⟩ }
  apply Set.Subset.antisymm
  · apply (show secondRing p ≤ A from ?_)
    apply Algebra.adjoin_le
    rintro _ (h | ⟨a,rfl⟩)
    · rcases h with h | h
      · rw [h,← chart_variables_down p]
        exact ⟨X p.i,by simp [Pivot.down,Pivot.w,chartVariables,ρ]⟩
      · rw [h,first_directions_eq,Pivot.e_j,mul_one]
        exact ⟨X p.j,rfl⟩
    · dsimp only
      rw [first_directions_eq,first_directions_eq,Pivot.e_j,mul_one]
      have hn : chartVariables p p.j ≠ 0 := fun he => chart_variables_scale p (by simp [Pivot.scale,he])
      rw [mul_div_cancel_left₀ _ hn]
      by_cases ha : a = p.i
      · rw [ha,Pivot.e_i]
        exact A.zero_mem
      by_cases hb : a = p.j
      · rw [hb,Pivot.e_j]
        exact A.one_mem
      rw [Pivot.e,ite_eq_right ha,ite_eq_right hb]
      exact ⟨X a,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact chart_image_mem p a

end SelmerRank.HigherRecord
