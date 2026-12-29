import SelmerRank.CubicPointIntegral

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
namespace TernaryCubic

theorem eval_transform_vec (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F)
    (x : Fin 3 → F) :
    MvPolynomial.eval x (f.transform g).val = g.det⁻¹ * MvPolynomial.eval (g *ᵥ x) f.val := by
  have h := f.evalAt_transform g (x 0) (x 1) (x 2)
  unfold evalAt at h
  rw [show ![x 0,x 1,x 2] = x by funext i;fin_cases i <;> rfl] at h
  convert h using 4
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem HasPoint.transform {f : TernaryCubic F} (hs : f.HasPoint)
    (g : Matrix (Fin 3) (Fin 3) F) (hg : g.det ≠ 0) : (f.transform g).HasPoint := by
  obtain ⟨x,hx,hz⟩ := hs
  have he : g *ᵥ (g⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),Matrix.one_mulVec]
  refine ⟨g⁻¹ *ᵥ x,?_,?_⟩
  · intro h
    rw [h,Matrix.mulVec_zero] at he
    exact hx he.symm
  · rw [eval_transform_vec,he,hz,mul_zero]

theorem hasPoint_transform_iff (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F)
    (hg : g.det ≠ 0) : (f.transform g).HasPoint ↔ f.HasPoint := by
  refine ⟨fun hs => ?_,fun hs => hs.transform g hg⟩
  have hh := hs.transform g⁻¹ (by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_ne_zero hg)
  rwa [transform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),transform_one] at hh

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- Local cubic minimisation for an arbitrary prescribed integral short equation.
The normalisation uses only field operations and is valid also above 2 and 3. -/
theorem soluble_integral_arrival (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (A B : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1)
    (hD : 4*A^3+27*B^2 ≠ 0)
    (ha : ternaryCubic_c4 f.coordinates = -48*A)
    (hb : ternaryCubic_c6 f.coordinates = -864*B) :
    ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v), g.det ≠ 0 ∧ (f.transform g).IsLocalIntegral v := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  obtain ⟨g,hg,he⟩ := soluble_shortModel v hInv f hp A B hD ha hb
  rcases he with he|⟨p,q,he,hg'⟩
  · exact ⟨g,hg,by rw [he];exact section_integral v A B hA hB⟩
  rcases le_or_gt (localValuation v p) 1 with hi|hi
  · exact ⟨g,hg,by rw [hg'];exact slope_integral v A B p q hA hB hi he⟩
  obtain ⟨m,hm,h⟩ := pole_integral v A B p q hA hB hi he
  refine ⟨g*m,by rw [Matrix.det_mul];exact mul_ne_zero hg hm,?_⟩
  rwa [←transform_mul,hg']

/-- In the integral polynomial coordinates used by H, the actual short
coefficients are the two invariant values divided by 6⁴ and 6⁶. -/
theorem admissibleCosets_nonempty (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (A B : LocalIntegers v)
    (hD : 4*(A:LocalField v)^3+27*(B:LocalField v)^2 ≠ 0)
    (ha : ternaryCubicExplicitInvariantPair.evalA f.coordinates = 6^4*(A:LocalField v))
    (hb : ternaryCubicExplicitInvariantPair.evalB f.coordinates = 6^6*(B:LocalField v)) :
    (admissibleCubicCosets v f).Nonempty := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  rw [(ternaryCubicExplicitInvariant_eval _).1] at ha
  rw [(ternaryCubicExplicitInvariant_eval _).2] at hb
  obtain ⟨g,hg,hi⟩ := soluble_integral_arrival v hInv f hp A B A.property B.property hD
    (by linear_combination ha / (-27)) (by linear_combination hb / (-54))
  exact ⟨_,g,hg,hi,rfl⟩

end TernaryCubic

end SelmerRank
