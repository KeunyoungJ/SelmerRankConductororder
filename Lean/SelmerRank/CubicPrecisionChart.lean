import SelmerRank.CubicPointArrival
import SelmerRank.TernaryCubicPrecision

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem cubic_localGL_first_column (x : Fin 3 → LocalField v)
    (hx : ∀ j,localValuation v (x j) ≤ 1) (i : Fin 3) (hi : x i = 1) :
    ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v), localGL v g ∧ ∀ j, g j 0 = x j := by
  fin_cases i
  · change x 0 = 1 at hi
    refine ⟨!![x 0,0,0;x 1,1,0;x 2,0,1],⟨?_,by simp [Matrix.det_fin_three,hi]⟩,?_⟩
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [hx]
    · intro j
      fin_cases j <;> rfl
  · change x 1 = 1 at hi
    refine ⟨!![x 0,1,0;x 1,0,0;x 2,0,1],⟨?_,by simp [Matrix.det_fin_three,hi,Valuation.map_neg]⟩,?_⟩
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [hx]
    · intro j
      fin_cases j <;> rfl
  · change x 2 = 1 at hi
    refine ⟨!![x 0,1,0;x 1,0,1;x 2,0,0],⟨?_,by simp [Matrix.det_fin_three,hi]⟩,?_⟩
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [hx]
    · intro j
      fin_cases j <;> rfl

theorem cubic_local_first_point (f : TernaryCubic (LocalField v)) (hs : f.HasPoint) :
    ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v), localGL v g ∧
      (f.transform g).coordinates 0 = 0 := by
  obtain ⟨x,hx,hz⟩ := hs
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Finite.exists_max (fun l => localValuation v (x l))
  have hi' := ((localValuation v).pos_iff.mpr hj).trans_le (hi j)
  let t := (x i)⁻¹
  let y : Fin 3 → LocalField v := fun l => t * x l
  have hiy : y i = 1 := inv_mul_cancel₀ ((localValuation v).pos_iff.mp hi')
  have hval : ∀ l, localValuation v (y l) ≤ 1 := by
    intro l
    rw [show y l = (x i)⁻¹*x l from rfl,map_mul,map_inv₀,inv_mul_le_one₀ hi']
    exact hi l
  obtain ⟨g,hg,he⟩ := cubic_localGL_first_column v y hval i hiy
  have hy : f.evalAt (y 0) (y 1) (y 2) = 0 := by
    have he' : f.evalAt (x 0) (x 1) (x 2) = 0 := by
      rw [TernaryCubic.evalAt,show ![x 0,x 1,x 2] = x by funext l;fin_cases l <;> rfl]
      exact hz
    rw [TernaryCubic.evalAt_eq] at he' ⊢
    dsimp [y]
    linear_combination t^3 * he'
  refine ⟨g,hg,?_⟩
  have hh : (f.transform g).evalAt 1 0 0 = 0 := by
    rw [TernaryCubic.evalAt_transform]
    simp only [he,mul_one,mul_zero,add_zero,hy]
  simpa [TernaryCubic.evalAt_eq] using hh

theorem cubicLocalCongruent_integral_transform (f h : TernaryCubic (LocalField v))
    (j : ℕ) (he : f.LocalCongruent v h j) (g : Matrix (Fin 3) (Fin 3) (LocalField v))
    (hg : localGL v g) : (f.transform g).LocalCongruent v (h.transform g) j := by
  have hd := TernaryCubic.scale_difference_integral v he
  have hi := TernaryCubic.transform_localGL_integral v _ hd g hg
  rw [TernaryCubic.scale_transform,TernaryCubic.difference_transform] at hi
  intro i
  have hc := hi i
  rwa [TernaryCubic.scale_coordinates,TernaryCubic.difference_coordinates,map_mul,map_inv₀,
    localUniformizerPow_value,inv_mul_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)] at hc

end SelmerRank
