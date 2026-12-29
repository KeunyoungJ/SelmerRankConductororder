import SelmerRank.HigherDiagonalLog
import SelmerRank.PolynomialSupportEvaluation

/-! Affine incidence equations of the two successive blowups.
Both chart changes are polynomial identities over an arbitrary ring. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} {R : Type} [CommRing R]

def firstChart (i : Fin n) (t : Fin n → R) (a : Fin n) : R :=
  if a = i then 0 else t a

def firstIncidence (i : Fin n) (x w u : Fin n → R) : Prop :=
  w i = 1 ∧ u i = 1 ∧ ∀ a, x a = x i * w a ∧ x a - 1 = (x i - 1) * u a

theorem first_chart_iff (i : Fin n) (x w u : Fin n → R) :
    firstIncidence i x w u ↔
      ∃ t : Fin n → R, t i = 0 ∧ ∀ a,
        w a = 1 + (x i - 1) * t a ∧ u a = 1 + x i * t a ∧
        x a = x i * (1 + (x i - 1) * t a) := by
  constructor
  · rintro ⟨hw,hu,h⟩
    refine ⟨fun a => u a - w a,by simp [hw,hu],fun a => ?_⟩
    obtain ⟨ha,hb⟩ := h a
    constructor
    · linear_combination hb - ha
    constructor
    · linear_combination hb - ha
    · linear_combination (1-x i) * ha + x i * hb
  · rintro ⟨t,ht,h⟩
    refine ⟨by simp [(h i).1,ht],by simp [(h i).2.1,ht],fun a => ?_⟩
    obtain ⟨ha,hb,hc⟩ := h a
    rw [ha,hb,hc]
    exact ⟨rfl,by ring⟩

theorem first_chart_unique (i : Fin n) (x w u t : Fin n → R)
    (h : ∀ a, w a = 1 + (x i - 1) * t a ∧ u a = 1 + x i * t a) :
    t = fun a => u a - w a := by
  funext a
  rw [(h a).1,(h a).2]
  ring


def secondIncidence (p : Pivot n) (t e : Fin n → R) : Prop :=
  t p.i = 0 ∧ e p.i = 0 ∧ e p.j = 1 ∧ ∀ a, t a = t p.j * e a

theorem second_chart_iff (p : Pivot n) (x w u e : Fin n → R) :
    firstIncidence p.i x w u ∧ secondIncidence p (fun a => u a - w a) e ↔
      ∃ s : Fin n → R, e = p.e s ∧ w = p.w s ∧ u = p.u s ∧ x = p.down s := by
  constructor
  · rintro ⟨h,_,hi,hj,he⟩
    obtain ⟨t,_,ht⟩ := (first_chart_iff _ _ _ _).mp h
    have hte := first_chart_unique _ x w u t (fun a => ⟨(ht a).1,(ht a).2.1⟩)
    let s := fun a => if a = p.i then x p.i else if a = p.j then t p.j else e a
    have hsi : s p.i = x p.i := by simp [s]
    have hsj : s p.j = t p.j := by simp [s,p.ne.symm]
    have hes : e = p.e s := by
      funext a
      by_cases ha : a = p.i
      · simp [ha,hi]
      by_cases hb : a = p.j
      · simp [hb,hj]
      simp [Pivot.e,ha,hb,s]
    have hs (a : Fin n) : t a = s p.j * p.e s a := by
      rw [hsj,← hes,hte]
      exact he a
    refine ⟨s,hes,?_,?_,?_⟩
    · funext a
      rw [(ht a).1,hs, Pivot.w,hsi,mul_assoc]
    · funext a
      rw [(ht a).2.1,hs,Pivot.u,hsi,mul_assoc]
    · funext a
      rw [(ht a).2.2,hs,Pivot.down,Pivot.w,hsi,mul_assoc (x p.i - 1)]
  · rintro ⟨s,rfl,rfl,rfl,rfl⟩
    have hs : p.down s p.i = s p.i := by simp [Pivot.down,Pivot.w]
    constructor
    · refine ⟨by simp [Pivot.w],by simp [Pivot.u],fun a => ?_⟩
      rw [hs,Pivot.down_sub_one]
      exact ⟨rfl,rfl⟩
    · refine ⟨by simp [Pivot.w,Pivot.u],p.e_i _,p.e_j _,fun a => ?_⟩
      simp only [Pivot.w,Pivot.u,p.e_j]
      ring


section Strict
variable (K : Type) [Field K]

def firstIdeal (i : Fin n) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range (firstChart i X))

def firstFactor (i : Fin n) : MvPolynomial (Fin n) K := X i * (X i - 1)

theorem first_factor_ne (i : Fin n) : firstFactor K i ≠ 0 := by
  refine mul_ne_zero (X_ne_zero _) (sub_ne_zero.mpr ?_)
  intro h
  have he := congrArg (eval (fun _ => (0:K))) h
  simp at he

def firstProjection (i : Fin n) : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
  eval₂Hom C (fun a => if a = i then X i else 0)

theorem first_projection (i : Fin n) :
    firstIdeal K i ≤ RingHom.ker (firstProjection K i) ∧
    (Ideal.Quotient.mk (firstIdeal K i)).comp (firstProjection K i) =
      Ideal.Quotient.mk (firstIdeal K i) := by
  constructor
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases h : a = i <;> simp [firstChart,h,firstProjection]
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp [firstProjection]
    · intro a
      by_cases h : a = i
      · simp [firstProjection,h]
      · have he : X a ∈ firstIdeal K i := by
          apply Ideal.subset_span
          exact ⟨a,by simp [firstChart,h]⟩
        simp [firstProjection,h,Ideal.Quotient.eq_zero_iff_mem.mpr he]

theorem first_saturation (i : Fin n) :
    let d := firstFactor K i
    let φ := algebraMap (MvPolynomial (Fin n) K) (Localization.Away d)
    ((Ideal.span {d} * firstIdeal K i).map φ).comap φ = firstIdeal K i := by
  let d := firstFactor K i
  let J := firstIdeal K i
  let r := firstProjection K i
  have hr : r d = d := by simp [r,d,firstProjection,firstFactor]
  ext f
  change algebraMap _ (Localization.Away d) f ∈ (Ideal.span {d} * J).map _ ↔ f ∈ J
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d)]
  constructor
  · rintro ⟨m,⟨k,rfl⟩,hm⟩
    have h := (first_projection K i).1 (Ideal.mul_le_right hm : d^k*f ∈ J)
    change r (d^k*f) = 0 at h
    rw [map_mul,map_pow,hr] at h
    have hf := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (first_factor_ne K i))
    have he := DFunLike.congr_fun (first_projection K i).2 f
    change Ideal.Quotient.mk J (r f) = Ideal.Quotient.mk J f at he
    rw [hf,map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  · intro hf
    exact ⟨d,Submonoid.mem_powers _,Ideal.mul_mem_mul (Ideal.mem_span_singleton_self d) hf⟩

end Strict


section Inverse
variable {K : Type} [Field K] (p : Pivot n)

def pivotDenominator (K : Type) [Field K] (p : Pivot n) : MvPolynomial (Fin n) K :=
  X p.i * (X p.i-1) * (X p.j-X p.i)

theorem eval_pivot_denominator (x : Fin n → K) :
    eval x (pivotDenominator K p) = x p.i * (x p.i-1) * (x p.j-x p.i) := by
  simp [pivotDenominator]

theorem pivot_denominator_down (s : Fin n → K) :
    eval (p.down s) (pivotDenominator K p) = p.scale s := by
  rw [eval_pivot_denominator,Pivot.down_sub,Pivot.e_j,Pivot.e_i]
  simp [Pivot.scale,Pivot.down,Pivot.w]
  ring

theorem pivot_inverse_down (s : Fin n → K) (h : p.scale s ≠ 0) :
    p.inverse (p.down s) = s := by
  have hz : s p.i ≠ 0 := fun he => h (by simp [Pivot.scale,he])
  have ho : s p.i - 1 ≠ 0 := fun he => h (by simp [Pivot.scale,he])
  have hj : s p.j ≠ 0 := fun he => h (by simp [Pivot.scale,he])
  have hi : p.down s p.i = s p.i := by simp [Pivot.down,Pivot.w]
  funext a
  rw [Pivot.inverse,hi]
  by_cases ha : a = p.i
  · simp [ha]
  rw [ite_eq_right ha,← hi,Pivot.down_sub,Pivot.down_sub,Pivot.e_i,Pivot.e_j,sub_zero,sub_zero,hi]
  by_cases hb : a = p.j
  · rw [ite_eq_left hb,hb]
    field_simp
  rw [ite_eq_right hb,Pivot.e,ite_eq_right ha,ite_eq_right hb]
  field_simp

def inverseNumerator (K : Type) [Field K] (p : Pivot n) (a : Fin n) : MvPolynomial (Fin n) K :=
  if a = p.i then pivotDenominator K p * X p.i
  else if a = p.j then (X p.j - X p.i)^2
  else (X a-X p.i) * (X p.i * (X p.i-1))

theorem inverse_numerator_eval (a : Fin n) (x : Fin n → K)
    (h : eval x (pivotDenominator K p) ≠ 0) :
    eval x (inverseNumerator K p a) = eval x (pivotDenominator K p) * p.inverse x a := by
  rw [eval_pivot_denominator] at h
  obtain ⟨⟨hi,ho⟩,hj⟩ := mul_ne_zero_iff.mp h |>.imp mul_ne_zero_iff.mp id
  rw [inverseNumerator,Pivot.inverse]
  split
  · rw [map_mul,eval_X]
  split <;> simp only [eval_pivot_denominator,map_mul,map_sub,map_one,map_pow,eval_X] <;>
    field_simp

end Inverse


section Pullback
variable {K : Type} [Field K] (p : Pivot n)

theorem inverse_polynomial (g : MvPolynomial (Fin n) K) :
    ∃ (m : ℕ) (f : MvPolynomial (Fin n) K), ∀ x : Fin n → K, eval x (pivotDenominator K p) ≠ 0 →
      eval x f = eval x (pivotDenominator K p)^m * eval (p.inverse x) g := by
  let d := pivotDenominator K p
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,fun x _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨r,u,hu⟩ := ha
    obtain ⟨s,v,hv⟩ := hb
    refine ⟨r+s,d^s*u+d^r*v,fun x hx => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hu x hx,hv x hx,map_add,pow_add]
    dsimp only [d]
    ring
  | mul_X a i ha =>
    obtain ⟨r,u,hu⟩ := ha
    refine ⟨r+1,u*inverseNumerator K p i,fun x hx => ?_⟩
    rw [map_mul,hu x hx,inverse_numerator_eval p i x hx,map_mul,eval_X,pow_succ]
    ring

theorem pivot_exceptional [Infinite K] (g : MvPolynomial (Fin n) K) (hg : g ≠ 0) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ ∀ x : Fin n → K, eval x f ≠ 0 →
      eval x (pivotDenominator K p) ≠ 0 ∧ eval (p.inverse x) g ≠ 0 := by
  obtain ⟨m,f,hf⟩ := inverse_polynomial p g
  obtain ⟨s,hs⟩ := mvPolynomial_exists_eval_ne_zero (firstFactor K p.i * X p.j * g)
    (mul_ne_zero (mul_ne_zero (first_factor_ne K _) (X_ne_zero _)) hg)
  rw [map_mul,map_mul,firstFactor,map_mul,map_sub,eval_X,eval_X,map_one] at hs
  have ht : p.scale s ≠ 0 := by
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,_⟩ := mul_ne_zero_iff.mp hs |>.imp
      (fun h => (mul_ne_zero_iff.mp h).imp mul_ne_zero_iff.mp id) id
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) hc
  have hd := (pivot_denominator_down p s).trans_ne ht
  refine ⟨pivotDenominator K p * f,fun he => ?_,fun x hx => ?_⟩
  · have he' := congrArg (eval (p.down s)) he
    rw [map_mul,hf _ hd,pivot_inverse_down p s ht,map_zero] at he'
    exact (mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ hd) (right_ne_zero_of_mul hs))) he'
  · rw [map_mul] at hx
    have he := left_ne_zero_of_mul hx
    rw [hf x he] at hx
    exact ⟨he,right_ne_zero_of_mul (right_ne_zero_of_mul hx)⟩

end Pullback

end SelmerRank.HigherRecord
