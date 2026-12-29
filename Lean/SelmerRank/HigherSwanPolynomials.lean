import SelmerRank.HigherSwanRoots
import SelmerRank.ShortTripling

/-! Coordinates of auxiliary torsion on the short equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter Polynomial WeierstrassCurve
open scoped Classical Topology
namespace SelmerRank.HigherRecord
variable {E : Type} [NormedField E] [CharZero E]

def shortTorsionX (p : ℕ) (a : E × E) : E[X] :=
  if p = 2 then X^3 + C a.1 * X + C a.2 else
    X^4 + C (2*a.1) * X^2 + C (4*a.2) * X - C (a.1^2/3)

theorem short_torsion_x_degree (p : ℕ) (a : E × E) :
    (shortTorsionX p a).natDegree = if p = 2 then 3 else 4 := by
  unfold shortTorsionX
  split
  · compute_degree!
  · compute_degree!

theorem short_torsion_x_monic (p : ℕ) (a : E × E) : (shortTorsionX p a).Monic := by
  unfold Monic leadingCoeff
  rw [short_torsion_x_degree]
  by_cases hp : p = 2 <;> simp only [shortTorsionX,hp,ite_true,ite_false,coeff_sub,coeff_add,
    coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] <;> norm_num

omit [CharZero E] in
theorem short_torsion_x_continuous (p i : ℕ) :
    Continuous (fun a : E × E => (shortTorsionX p a).coeff i) := by
  by_cases hp : p = 2 <;> simp only [shortTorsionX,hp,ite_true,ite_false,coeff_sub,coeff_add,
    coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] <;> split_ifs <;> fun_prop

theorem short_torsion_x_eval (p : ℕ) (W : WeierstrassCurve E) (x : E) :
    (shortTorsionX p (W.a₄,W.a₆)).eval x = 0 ↔
      if p = 2 then shortRhs W x = 0 else shortPsi3 W x = 0 := by
  by_cases hp : p = 2
  · simp [shortTorsionX,hp,shortRhs]
  simp only [shortTorsionX,hp,ite_false,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold shortPsi3 shortRhs shortTangentNumerator
  constructor <;> intro he
  · linear_combination 3*he
  · linear_combination he/3

omit [CharZero E] in
theorem short_torsion_y_near [IsAlgClosed E] (a : E) (y : E) (hy : y^2 = a)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ b in 𝓝 a, ∃ z : E, z^2 = b ∧ ‖y-z‖ < r := by
  have he := near_polynomial_root (fun c : E => X^2-C c) a
    (fun _ => monic_X_pow_sub_C _ (by decide)) (fun _ => by rw [natDegree_X_pow_sub_C,natDegree_X_pow_sub_C])
    (by rw [natDegree_X_pow_sub_C]; decide)
    (fun i => by simp [coeff_X_pow,coeff_C]; split_ifs <;> fun_prop)
    y (by simp [hy]) r hr
  simpa [sub_eq_zero] using he

theorem short_torsion_x_iff (p : ℕ) (hp : p = 2 ∨ p = 3)
    (W : WeierstrassCurve E) [W.IsShortNF] [W.IsElliptic]
    (x y : E) (h : W.toAffine.Nonsingular x y) :
    (shortTorsionX p (W.a₄,W.a₆)).eval x = 0 ↔ p • Affine.Point.some x y h = 0 := by
  rw [short_torsion_x_eval]
  rcases hp with rfl|rfl
  · simp only [ite_true,←shortPoint_equation W x y h]
    constructor
    · intro he
      exact shortPoint_double_zero_of_y_zero W x y h (by by_contra h'; exact (pow_ne_zero _ h') he)
    · intro ht
      by_contra hn
      obtain ⟨_,ha⟩ := shortPoint_double_formula W x y h (fun hy => hn (by rw [hy]; simp))
      rw [ht] at ha
      contradiction
  · simp only [show (3:ℕ) ≠ 2 by decide,ite_false]
    exact (shortPoint_triple_zero_iff W x y h).symm

theorem short_torsion_xy_near [IsAlgClosed E] (p : ℕ) (a : E × E) (x y : E)
    (hx : (shortTorsionX p a).eval x = 0) (hy : y^2 = x^3+a.1*x+a.2)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ b in 𝓝 a, ∃ u z : E, (shortTorsionX p b).eval u = 0 ∧
      z^2 = u^3+b.1*u+b.2 ∧ ‖x-u‖ < r ∧ ‖y-z‖ < r := by
  let f := fun c : (E × E) × E => c.2^3+c.1.1*c.2+c.1.2
  have hf : Continuous f := by unfold f; fun_prop
  have he := hf.continuousAt (x:=(a,x)) |>.eventually
    (short_torsion_y_near (f (a,x)) y hy r hr)
  rw [nhds_prod_eq] at he
  obtain ⟨s,hs,t,ht,he'⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp ht
  have hx' := near_polynomial_root (shortTorsionX p) a (short_torsion_x_monic p)
    (fun _ => by rw [short_torsion_x_degree,short_torsion_x_degree])
    (by rw [short_torsion_x_degree]; split <;> decide)
    (fun i => (short_torsion_x_continuous p i).continuousAt) x hx (min δ r) (lt_min hδ hr)
  filter_upwards [hs,hx'] with b hb hc
  obtain ⟨u,hu,hd⟩ := hc
  have ht' : u ∈ t := hδ' (by rw [Metric.mem_ball,dist_comm,dist_eq_norm]; exact (lt_min_iff.mp hd).1)
  obtain ⟨z,hz,hd'⟩ := he' (show (b,u) ∈ s ×ˢ t from ⟨hb,ht'⟩)
  exact ⟨u,z,hu,hz,(lt_min_iff.mp hd).2,hd'⟩

end SelmerRank.HigherRecord

