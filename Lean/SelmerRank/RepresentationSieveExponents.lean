import SelmerRank.RepresentationArithmetic
import SelmerRank.RawRecordSaving

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank

/-- Fix polynomial losses before choosing the modulus, divisor and
torus cutoffs. All inequalities are strict and leave a positive saving. -/
theorem representation_sieve_parameters (V : SelmerRepresentation) (n : ℕ) (hn : 0 < n)
    (C C₁ : ℝ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ a b ρ ε : ℝ, 0 < a ∧ a < 1/4 ∧ 0 < b ∧ b < a/2 ∧
      b < 1/(3*(V.discDegree:ℝ)) ∧ b < (5/6*a)/(8*(C+1)) ∧
      0 < ρ ∧ (V.dim:ℝ)*ρ < b/(8*(V.discDegree:ℝ)) ∧
      (V.dim:ℝ)*ρ < 1/(4*(V.discDegree:ℝ)) ∧
      0 < ε ∧ ε ≤ 1/10 ∧
      a*(C₁*(V.dim:ℝ)+3) < 1/(4*(V.discDegree:ℝ)*n) ∧
      (1/(V.discDegree:ℝ)+ρ)*((V.dim:ℝ)-1/2) < 5/6-1/(4*(V.discDegree:ℝ)) := by
  let e : ℝ := V.discDegree
  let d : ℝ := V.dim
  have he : 0 < e := by cases V <;> norm_num [e,SelmerRepresentation.discDegree]
  have hd : 0 < d := by cases V <;> norm_num [d,SelmerRepresentation.dim]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hde : d/e = 5/6 := by
    apply (div_eq_iff he.ne').mpr
    have hh := (representation_degrees V).1
    have hh' : (6:ℝ)*d=5*e := by dsimp [d,e]; exact_mod_cast hh
    linarith
  let a := min (1/8) (1/(8*e*n*(C₁*d+3)))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1/8 := min_le_left _ _
  have ha₂ : a ≤ 1/(8*e*n*(C₁*d+3)) := min_le_right _ _
  let b := min (a/4) (min (1/(6*e)) ((5/6*a)/(16*(C+1))))
  have hb : 0 < b := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hb₁ : b ≤ a/4 := min_le_left _ _
  have hb₂ : b ≤ 1/(6*e) := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ (5/6*a)/(16*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := min (b/(16*e*d)) (1/(8*e*d))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₁ : ρ ≤ b/(16*e*d) := min_le_left _ _
  have hρ₂ : ρ ≤ 1/(8*e*d) := min_le_right _ _
  refine ⟨a,b,ρ,1/10,ha,by linarith,hb,by linarith,?_,?_,hρ,?_,?_,by norm_num,by norm_num,?_,?_⟩
  · change b < 1/(3*e)
    exact hb₂.trans_lt (by apply div_lt_div_of_pos_left (by norm_num) (by positivity); linarith)
  · exact hb₃.trans_lt (by apply div_lt_div_of_pos_left (by positivity) (by positivity); linarith)
  · change d*ρ < b/(8*e)
    have hh := (le_div_iff₀ (by positivity : 0 < 16*e*d)).mp hρ₁
    have hh' : d*ρ ≤ b/(16*e) := (le_div_iff₀ (by positivity : 0 < 16*e)).mpr (by linarith)
    exact hh'.trans_lt (by apply div_lt_div_of_pos_left hb (by positivity); linarith)
  · change d*ρ < 1/(4*e)
    have hh := (le_div_iff₀ (by positivity : 0 < 8*e*d)).mp hρ₂
    have hh' : d*ρ ≤ 1/(8*e) := (le_div_iff₀ (by positivity : 0 < 8*e)).mpr (by linarith)
    exact hh'.trans_lt (by apply div_lt_div_of_pos_left (by norm_num) (by positivity); linarith)
  · change a*(C₁*d+3) < 1/(4*e*n)
    have hh := (le_div_iff₀ (by positivity : 0 < 8*e*n*(C₁*d+3))).mp ha₂
    have hh' : a*(C₁*d+3) ≤ 1/(8*e*n) := (le_div_iff₀ (by positivity : 0 < 8*e*n)).mpr (by linarith)
    exact hh'.trans_lt (by apply div_lt_div_of_pos_left (by norm_num) (by positivity); nlinarith [mul_pos he hn'])
  · change (1/e+ρ)*(d-1/2) < 5/6-1/(4*e)
    have hh := (le_div_iff₀ (by positivity : 0 < 8*e*d)).mp hρ₂
    have hh' : d*ρ ≤ 1/(8*e) := (le_div_iff₀ (by positivity : 0 < 8*e)).mpr (by linarith)
    have hd' : d*(1/e)=5/6 := by rw [mul_one_div]; exact hde
    have he' : 0 < 1/(8*e) := by positivity
    have he'' : (1:ℝ)/(2*e)=4*(1/(8*e)) := by field_simp; ring
    have he''' : (1:ℝ)/(4*e)=2*(1/(8*e)) := by field_simp; ring
    have he'''' : (1:ℝ)/e/2=1/(2*e) := by ring
    nlinarith only [hh',hd',he',he'',he''',he'''',hρ]

theorem small_factor_divisor (L : ℝ) (hL : 1 ≤ L) (xs : List ℝ)
    (hx : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ L) (hprod : L < xs.prod) :
    ∃ ys : List ℝ, ys.Sublist xs ∧ L < ys.prod ∧ ys.prod ≤ L^2 := by
  induction xs with
  | nil => simpa using (hprod.not_ge hL).elim
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ L := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    by_cases ht : L < xs.prod
    · obtain ⟨ys,hy,hy',hy''⟩ := ih hxs ht
      exact ⟨ys,hy.cons x,hy',hy''⟩
    · refine ⟨x::xs,List.Sublist.refl _,hprod,?_⟩
      have h₁ := hx x (List.mem_cons_self)
      rw [List.prod_cons,pow_two]
      exact mul_le_mul h₁.2 (le_of_not_gt ht) (List.prod_nonneg fun y hy => (hxs y hy).1.trans' zero_le_one) (zero_le_one.trans hL)

/-- A positive lower bound on every side length forces a saving in
each proper projection. This is the common representation-lattice
estimate after the coordinate boxes have been constructed. -/
theorem representation_projection_bound {I : Type} [Fintype I] (w : I → ℝ) (Z κ B : ℝ)
    (hZ : 1 ≤ Z) (hκ : 0 < κ)
    (hw : ∀ i, Z^κ ≤ w i) (hprod : ∏ i, w i ≤ B*Z^(5/6:ℝ))
    (S : Finset I) (hS : S ≠ Finset.univ) :
    ∏ i ∈ S, w i ≤ B*Z^(5/6-κ) := by
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hw' : ∀ i, 1 ≤ w i := fun i => (Real.one_le_rpow hZ hκ.le).trans (hw i)
  obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by by_contra! hh; exact hS (Finset.eq_univ_of_forall hh)
  have hs : S ⊆ Finset.univ.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj),Finset.mem_univ _⟩
  apply (Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun j _ => zero_le_one.trans (hw' j)) (fun j _ _ => hw' j)).trans
  rw [Real.rpow_sub hz,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hz _)]
  exact (mul_le_mul_of_nonneg_left (hw i) (Finset.prod_nonneg fun j _ => zero_le_one.trans (hw' j))).trans
    ((Finset.prod_erase_mul Finset.univ w (Finset.mem_univ i)).le.trans hprod)

end SelmerRank
