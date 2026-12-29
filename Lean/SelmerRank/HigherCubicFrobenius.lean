import SelmerRank.HigherCubicPolar
import Mathlib.FieldTheory.Finite.Basic

/-! Descent of a projectively fixed point and construction of such a point
in a Frobenius-stable secant of a ternary cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L
local notation "q" => Fintype.card k
local notation "V" => Fin 3 → L

theorem cubic_frobenius_fixed (x : L) (hx : σ x = x) : ∃ y : k, φ y = x := by
  by_contra hn
  let p : L[X] := Polynomial.X^q - Polynomial.X
  let S := Finset.univ.image φ
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have hc : (insert x S).val ⊆ p.roots := by
    intro z hz
    rw [Polynomial.mem_roots hp,Polynomial.IsRoot,show p = Polynomial.X^q - Polynomial.X from rfl,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
    rcases Finset.mem_insert.mp (show z ∈ insert x S from hz) with h|h
    · exact h.symm ▸ hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    rw [←map_pow,FiniteField.pow_card]
  have h := Polynomial.card_le_degree_of_subset_roots hc
  rw [Finset.card_insert_of_notMem (fun e => hn (by
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp e
      exact ⟨y,he⟩)),Finset.card_image_of_injective _ (φ).injective,Finset.card_univ,
    show p.natDegree = q from FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card] at h
  omega

theorem cubic_descent (a : Fin 10 → k) (x : V) (hx : x ≠ 0)
    (h : cubicValue (φ ∘ a) x = 0) (r : L) (hr : σ ∘ x = r • x) :
    ∃ z : Fin 3 → k, z ≠ 0 ∧ cubicValue a z = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hr₀ : r ≠ 0 := fun he => hi ((σ).injective (by
    rw [he,zero_smul] at hr
    exact (congrFun hr i).trans (map_zero σ).symm))
  have hfix (j : Fin 3) : σ (x j / x i) = x j / x i := by
    rw [map_div₀,show σ (x j) = r*x j from congrFun hr j,
      show σ (x i) = r*x i from congrFun hr i,mul_div_mul_left _ _ hr₀]
  choose z hz using fun j => cubic_frobenius_fixed _ (hfix j)
  refine ⟨z,fun e => hi (by
    have e' := hz i
    rw [e,Pi.zero_apply,map_zero,div_self hi] at e'
    exact (zero_ne_one e').elim),?_⟩
  apply (φ).injective
  rw [map_zero,←cubic_value_map]
  have e : φ ∘ z = (x i)⁻¹ • x := by
    funext j
    exact (hz j).trans (div_eq_inv_mul _ _)
  rw [e,cubic_value_scale,h,mul_zero]

theorem cubic_secant_parameter (a b : L) (ha : a ≠ 0) :
    ∃ t : L, a * σ t * t = 1 + b * σ t := by
  let p : L[X] := Polynomial.C a * Polynomial.X^(q+1) - Polynomial.C b * Polynomial.X^q - 1
  have hp : p.degree ≠ 0 := by
    have h : p.coeff (q+1) ≠ 0 := by
      simp [p,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,ha]
    exact fun e => h (coeff_eq_zero_of_degree_lt (by rw [e]; exact_mod_cast Nat.succ_pos q))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  refine ⟨t,?_⟩
  simp [IsRoot,p,pow_succ] at ht
  change a * t^q * t = 1 + b * t^q
  linear_combination ht

theorem cubic_secant_fixed (a : Fin 10 → k) (x : V) (hx : x ≠ 0)
    (hs : cubicSingular (φ ∘ a) x) (ht : cubicSingular (φ ∘ a) (σ ∘ x))
    (h : (Matrix.of (fun i j => ![x,σ ∘ x,σ ∘ (σ ∘ x)] j i) :
      Matrix (Fin 3) (Fin 3) L).det = 0) :
    ∃ z : Fin 3 → k, z ≠ 0 ∧ cubicValue a z = 0 := by
  let y := σ ∘ x
  have hy : y ≠ 0 := fun e => hx (funext fun i =>
    (σ).injective ((congrFun e i).trans (map_zero σ).symm))
  by_cases hd : ∃ c : L, c • y = x
  · obtain ⟨c,hc⟩ := hd
    have hn : c ≠ 0 := fun e => hx (by rw [←hc,e,zero_smul])
    exact cubic_descent a x hx hs.1 c⁻¹ (by change y = _; rw [←hc,inv_smul_smul₀ hn])
  let M : Matrix (Fin 3) (Fin 3) L := Matrix.of fun i j => ![x,y,σ ∘ y] j i
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  change M *ᵥ u = 0 at he
  have hh : u 0 • x + u 1 • y + u 2 • (σ ∘ y) = 0 := by
    rw [←he]
    funext i
    simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
  have hi (r s : L) (e : r • x + s • y = 0) : r = 0 ∧ s = 0 := by
    have hr : r = 0 := by
      by_contra hr
      apply hd
      refine ⟨r⁻¹ * (-s),?_⟩
      rw [mul_smul,neg_smul,←eq_neg_of_add_eq_zero_left e,inv_smul_smul₀ hr]
    rw [hr,zero_smul,zero_add] at e
    exact ⟨hr,(smul_eq_zero.mp e).resolve_right hy⟩
  have hn : u 2 ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at hh
    exact hu (by funext i; fin_cases i
                 · exact (hi _ _ hh).1
                 · exact (hi _ _ hh).2
                 · exact e)
  have hf : σ ∘ y = (-(u 2)⁻¹*u 0) • x + (-(u 2)⁻¹*u 1) • y := by
    rw [mul_smul,mul_smul,←smul_add,neg_smul,eq_neg_of_add_eq_zero_left hh,
      smul_neg,neg_neg,inv_smul_smul₀ hn]
  have h₀ : -(u 2)⁻¹ * u 0 ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at hf
    obtain ⟨c,hc⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic k L).surjective (-(u 2)⁻¹*u 1)
    have e' : y = c • x := by
      funext i
      apply (σ).injective
      change σ (y i) = σ ((c • x) i)
      rw [show σ (y i) = (-(u 2)⁻¹*u 1) * y i from congrFun hf i,Pi.smul_apply,
        smul_eq_mul,map_mul,show σ c = _ from hc]
      rfl
    exact hd ⟨c⁻¹,by rw [e',inv_smul_smul₀ (fun e => hy (by rw [e',e,zero_smul]))]⟩
  obtain ⟨t,ht'⟩ := cubic_secant_parameter _ (-(u 2)⁻¹*u 1) h₀
  exact cubic_descent a (x+t • y)
    (fun e => hd ⟨-t,by rw [neg_smul,eq_neg_of_add_eq_zero_left e]⟩)
    (cubic_singular_line _ _ _ hs ht t) (-(u 2)⁻¹*u 0 * σ t) (by
      have hsum : σ ∘ (x+t • y) = y + σ t • (σ ∘ y) := by
        funext i
        change σ (x i + t*y i) = σ (x i) + σ t * σ (y i)
        rw [map_add,map_mul]
      rw [hsum,hf,smul_add,smul_add,smul_smul,smul_smul,smul_smul,ht',
        add_comm y,add_assoc,add_smul,one_smul,mul_comm (σ t),mul_comm (σ t),
        add_comm _ y])
theorem cubic_singular_frobenius (a : Fin 10 → k) (x : V)
    (hs : cubicSingular (φ ∘ a) x) : cubicSingular (φ ∘ a) (σ ∘ x) := by
  have he : (σ).toRingHom ∘ (φ ∘ a) = φ ∘ a := funext fun i => (σ).commutes _
  constructor
  · change cubicValue _ ((σ).toRingHom ∘ x) = 0
    rw [←he,cubic_value_map,hs.1,map_zero]
  · change cubicGradient _ ((σ).toRingHom ∘ x) = 0
    rw [←he,cubic_gradient_map,hs.2]
    funext i
    exact map_zero _

theorem cubic_geometric_singular (a : Fin 10 → k) (h₂ : (2:k) ≠ 0)
    (x : V) (hx : x ≠ 0) (hs : cubicSingular (φ ∘ a) x)
    (hn : ¬cubicSmoothPoint a) :
    ∃ c : k, ternaryCubicHessianCoeffs a = fun i => c*a i := by
  have ht := cubic_singular_frobenius a x hs
  let M : Matrix (Fin 3) (Fin 3) L := Matrix.of fun i j => ![x,σ ∘ x,σ ∘ (σ ∘ x)] j i
  by_cases hd : M.det = 0
  · obtain ⟨z,hz,he⟩ := cubic_secant_fixed a x hx hs ht hd
    have hg : cubicGradient a z = 0 := by
      by_contra e
      exact hn ⟨z,hz,he,Function.ne_iff.mp e⟩
    refine ⟨0,?_⟩
    rw [cubic_rational_singular a z h₂ hz ⟨he,hg⟩ hn]
    simp
    rfl
  by_cases ha : a = 0
  · exact ⟨0,by rw [ha]; funext i; fin_cases i <;> simp [ternaryCubicHessianCoeffs]⟩
  exact cubicSplitLinear_hessian_descend a ha
    (cubic_three_singular _ x _ _ hs ht (cubic_singular_frobenius _ _ ht) hd)


end SelmerRank.HigherRecord
