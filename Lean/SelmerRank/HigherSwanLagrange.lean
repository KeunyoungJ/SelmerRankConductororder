import SelmerRank.HigherSwanInterpolation

/-! The top coefficient of the integral remainder at the conjugates
of a uniformizer and the divisibility test from a unique smallest order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {ι F : Type} [Fintype ι] [Field F] (u : ι → F)

theorem lower_lagrange_coeff (r : ι → F) :
    (Lagrange.interpolate Finset.univ u r).coeff (Fintype.card ι - 1) =
      ∑ i, r i / (Lagrange.nodal (Finset.univ.erase i) u).eval (u i) := by
  rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Lagrange.nodal_erase_eq_nodal_div hi,Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    mul_comm _ (C (r i)),coeff_C_mul,coeff_C_mul]
  have hc : (Lagrange.nodal (Finset.univ.erase i) u).natDegree = Fintype.card ι - 1 := by
    rw [Lagrange.natDegree_nodal,Finset.card_erase_of_mem hi,Finset.card_univ]
  rw [←hc,show (Lagrange.nodal (Finset.univ.erase i) u).coeff
    (Lagrange.nodal (Finset.univ.erase i) u).natDegree = 1 from Lagrange.nodal_monic,
    mul_one,div_eq_mul_inv]

variable {A : Type} [CommRing A] (f : A →+* F) (v : ι → A)

omit [Fintype ι] in
theorem lower_nodal_map (s : Finset ι) (i : ι) :
    (Lagrange.nodal s (f ∘ v)).eval (f (v i)) = f ((Lagrange.nodal s v).eval (v i)) := by
  rw [Lagrange.eval_nodal,Lagrange.eval_nodal,map_prod]
  simp only [Function.comp_apply,map_sub]

theorem lower_integral_lagrange [IsDomain A] (hf : Function.Injective f)
    (hv : Function.Injective v) (P : Polynomial A) :
    ∃ a : A, f a = ∑ i, f (P.eval (v i)) / f ((Lagrange.nodal (Finset.univ.erase i) v).eval (v i)) := by
  let N := Lagrange.nodal Finset.univ v
  let Q := P %ₘ N
  let r := fun i => f (P.eval (v i))
  have hd : (Q.map f).degree < ↑((Finset.univ : Finset ι).card : ℕ) := by
    rw [degree_map_eq_of_injective hf]
    exact (degree_modByMonic_lt P (Lagrange.nodal_monic)).trans_eq (Lagrange.degree_nodal)
  have he : Q.map f = Lagrange.interpolate Finset.univ (f ∘ v) r := by
    apply Lagrange.eq_interpolate_of_eval_eq r (hf.comp hv).injOn hd
    intro i hi
    rw [Function.comp_apply,eval_map]
    have hn : N.eval (v i) = 0 := Lagrange.eval_nodal_at_node hi
    rw [show Q = P %ₘ N from rfl,eval₂_modByMonic_eq_self_of_root (by
      rw [eval₂_at_apply,hn,map_zero])]
    exact eval₂_at_apply _ _
  refine ⟨Q.coeff (Fintype.card ι - 1),?_⟩
  rw [←coeff_map,he,lower_lagrange_coeff]
  exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply,lower_nodal_map]


theorem lower_unique_dvd [IsDomain A] [IsLocalRing A] (hf : Function.Injective f)
    (hv : Function.Injective v) (P : Polynomial A) (z : ι)
    (hd : ∀ i, ∃ u : Aˣ, (Lagrange.nodal (Finset.univ.erase i) v).eval (v i) =
      u.val * (Lagrange.nodal (Finset.univ.erase z) v).eval (v z))
    (h : ∀ i, i ≠ z → ∃ c ∈ IsLocalRing.maximalIdeal A, P.eval (v i) = c * P.eval (v z)) :
    (Lagrange.nodal (Finset.univ.erase z) v).eval (v z) ∣ P.eval (v z) := by
  let D := (Lagrange.nodal (Finset.univ.erase z) v).eval (v z)
  have hn : D ≠ 0 := by
    unfold D
    rw [Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (hv.ne (Finset.mem_erase.mp hi).1.symm)
  obtain ⟨a,ha⟩ := lower_integral_lagrange f v hf hv P
  choose u hu using hd
  let b := fun i => ((u i)⁻¹).val * P.eval (v i)
  have he : D*a = ∑ i, b i := by
    apply hf
    rw [map_mul,ha,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu,map_mul,show b i = ((u i)⁻¹).val * P.eval (v i) from rfl,map_mul]
    have h₁ : f D ≠ 0 := fun e => hn (hf (e.trans (map_zero f).symm))
    have h₂ : f (u i).val ≠ 0 := (u i).isUnit.map f |>.ne_zero
    have ht : f ((u i)⁻¹).val = (f (u i).val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←map_mul,Units.inv_mul,map_one]
    rw [ht]
    change f D * (_ / (_ * f D)) = _
    field_simp
  have hz : b z = P.eval (v z) := by
    have hz' := hu z
    change D = (u z).val * D at hz'
    have hu' : (u z).val = 1 := mul_right_cancel₀ hn (hz'.symm.trans (one_mul D).symm)
    rw [show b z = ((u z)⁻¹).val * P.eval (v z) from rfl,show u z = 1 from Units.ext hu',inv_one,Units.val_one,one_mul]
  have hr (i : ι) :
      ∃ c ∈ IsLocalRing.maximalIdeal A, i ∈ Finset.univ.erase z → b i = c * P.eval (v z) := by
    by_cases hi : i = z
    · subst i
      exact ⟨0,zero_mem _,fun h => ((Finset.mem_erase.mp h).1 rfl).elim⟩
    obtain ⟨c,hc,hd'⟩ := h i hi
    refine ⟨((u i)⁻¹).val * c,Ideal.mul_mem_left _ _ hc,?_⟩
    intro _
    rw [show b i = ((u i)⁻¹).val * P.eval (v i) from rfl,hd',mul_assoc]
  choose c hc hc' using hr
  let y := ∑ i ∈ Finset.univ.erase z, c i
  have hy : y ∈ IsLocalRing.maximalIdeal A := Ideal.sum_mem _ (fun i _ => hc i)
  have hs : IsUnit (1+y) := by
    rw [←sub_neg_eq_add]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.maximalIdeal A).neg_mem hy)
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ z),hz,
    Finset.sum_congr rfl hc',←Finset.sum_mul,show P.eval (v z) + y * P.eval (v z) = (1+y)*P.eval (v z) by ring] at he
  obtain ⟨e,he₁⟩ := hs
  refine ⟨a * (e⁻¹).val,?_⟩
  rw [←mul_assoc,he,←he₁,mul_assoc,mul_comm (P.eval (v z)),←mul_assoc,Units.mul_inv,one_mul]

end SelmerRank.HigherRecord
