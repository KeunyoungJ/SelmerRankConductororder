import SelmerRank.QuarticAction

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

def BinaryQuartic.normalizedA (f : BinaryQuartic F) : F := -f.I/48
def BinaryQuartic.normalizedB (f : BinaryQuartic F) : F := -f.J/1728
def BinaryQuartic.nonsingular (f : BinaryQuartic F) : Prop := 4*f.I^3-f.J^2 ≠ 0

omit [CharZero F] in
theorem BinaryQuartic.normalized_transform (f : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F)
    (hg : g.det ≠ 0) :
    (f.transform g).normalizedA = f.normalizedA ∧ (f.transform g).normalizedB = f.normalizedB ∧
      ((f.transform g).nonsingular ↔ f.nonsingular) := by
  simp [normalizedA,normalizedB,nonsingular,transform_I f g hg,transform_J f g hg]

omit [CharZero F] in
theorem BinaryQuartic.a1_ne_zero_of_root (f : BinaryQuartic F) (hf : f.nonsingular) (h0 : f.a₀ = 0) :
    f.a₁ ≠ 0 := by
  intro h1
  apply hf
  unfold BinaryQuartic.I BinaryQuartic.J
  rw [h0,h1]
  ring

theorem BinaryQuartic.eq_trivial_of_normalized_root (f : BinaryQuartic F)
    (h0 : f.a₀ = 0) (h1 : f.a₁ = 4) (h2 : f.a₂ = 0) :
    f = trivialQuartic f.normalizedA f.normalizedB := by
  have h3 : f.a₃ = 4*f.normalizedA := by
    unfold normalizedA I
    rw [h0,h1,h2]
    ring
  have h4 : f.a₄ = 4*f.normalizedB := by
    unfold normalizedB J
    rw [h0,h1,h2]
    ring
  apply eq_of_eval_eq
  intro x y
  simp only [eval,trivialQuartic]
  rw [← h3,← h4,h0,h1,h2]

theorem BinaryQuartic.root_normalization (f : BinaryQuartic F) (hf : f.nonsingular) (h0 : f.a₀ = 0) :
    ∃ g : Matrix (Fin 2) (Fin 2) F, g.det ≠ 0 ∧ f.transform g = trivialQuartic f.normalizedA f.normalizedB := by
  have h1 := f.a1_ne_zero_of_root hf h0
  let t := 4/f.a₁
  have ht : t ≠ 0 := div_ne_zero (by norm_num) h1
  let g : Matrix (Fin 2) (Fin 2) F := !![t,0;0,1]
  have hg : g.det = t := by simp [g,Matrix.det_fin_two_of]
  let f' := f.transform g
  have h0' : f'.a₀ = 0 := by simp [f',BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,g,hg,h0]
  have h1' : f'.a₁ = 4 := by
    unfold f' BinaryQuartic.transform BinaryQuartic.substitute BinaryQuartic.scaleCoeffs
    rw [hg]
    simp [g,h0]
    dsimp [t]
    field_simp
  let u := -f'.a₂/12
  let h : Matrix (Fin 2) (Fin 2) F := !![1,u;0,1]
  have hh : h.det = 1 := by simp [h,Matrix.det_fin_two_of]
  let f'' := f'.transform h
  have h0'' : f''.a₀ = 0 := by simp [f'',BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h,hh,h0']
  have h1'' : f''.a₁ = 4 := by simp [f'',BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h,hh,h0',h1']
  have h2'' : f''.a₂ = 0 := by
    simp [f'',BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h,hh,h0',h1',u]
    ring
  refine ⟨g*h,by rw [Matrix.det_mul,hg,hh,mul_one]; exact ht,?_⟩
  rw [← transform_mul]
  change f'' = _
  rw [f''.eq_trivial_of_normalized_root h0'' h1'' h2'']
  have he := f.normalized_transform g (hg.trans_ne ht)
  have he' := f'.normalized_transform h (hh.trans_ne one_ne_zero)
  change f''.normalizedA = f'.normalizedA ∧ f''.normalizedB = f'.normalizedB ∧ _ at he'
  rw [he'.1,he'.2.1,he.1,he.2.1]

theorem BinaryQuartic.rational_root_trivial (f : BinaryQuartic F) (hf : f.nonsingular)
    (x y : F) (hxy : x ≠ 0 ∨ y ≠ 0) (hr : f.eval x y = 0) :
    ∃ g : Matrix (Fin 2) (Fin 2) F, g.det ≠ 0 ∧ f.transform g = trivialQuartic f.normalizedA f.normalizedB := by
  have hm : ∃ h : Matrix (Fin 2) (Fin 2) F, h.det ≠ 0 ∧ h 0 0 = x ∧ h 1 0 = y := by
    by_cases hx : x = 0
    · refine ⟨!![x,1;y,0],?_,rfl,rfl⟩
      simpa [Matrix.det_fin_two_of] using neg_ne_zero.mpr (hxy.resolve_left (not_not.mpr hx))
    · refine ⟨!![x,0;y,1],?_,rfl,rfl⟩
      simpa [Matrix.det_fin_two_of] using hx
  obtain ⟨h,hd,hx,hy⟩ := hm
  let f' := f.transform h
  have he := f.normalized_transform h hd
  have h0 : f'.a₀ = 0 := by
    have hh := f.transform_eval h 1 0
    rw [mul_one,mul_zero,add_zero,mul_one,mul_zero,add_zero,hx,hy,hr,mul_zero] at hh
    simpa [BinaryQuartic.eval,f'] using hh
  obtain ⟨g,hg,hg'⟩ := f'.root_normalization (he.2.2.mpr hf) h0
  refine ⟨h*g,by rw [Matrix.det_mul]; exact mul_ne_zero hd hg,?_⟩
  rw [← transform_mul]
  change f'.transform g = _
  rw [hg',he.1,he.2.1]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem shiftedPointQuartic_transform (A B x y t : LocalField v) (hx : x ≠ 0) (ht : t ≠ 0)
    (he : y^2=x^3+A*x+B) :
    (pointQuartic A x y).transform !![t,y/x;0,1] = shiftedPointQuartic v A B x y t := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  apply BinaryQuartic.eq_of_eval_eq
  intro X Y
  rw [BinaryQuartic.transform_eval,shiftedPointQuartic_eval v _ _ _ _ _ hx ht he,Matrix.det_fin_two_of]
  simp

theorem pointQuartic_has_integral_transform (A B x y : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (he : y^2=x^3+A*x+B) :
    ∃ g : Matrix (Fin 2) (Fin 2) (LocalField v), g.det ≠ 0 ∧
      BinaryQuartic.IsLocalIntegral v ((pointQuartic A x y).transform g) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  by_cases hx : localValuation v x ≤ 1
  · exact ⟨1,by simp,by rw [BinaryQuartic.transform_one]; exact pointQuartic_integral_of_x_integral v A B x y hA hB hx he⟩
  · obtain ⟨t,ht,hi⟩ := shiftedPointQuartic_integral v A B x y hA hB (lt_of_not_ge hx) he
    refine ⟨!![t,y/x;0,1],by simpa [Matrix.det_fin_two_of] using ht,?_⟩
    rw [shiftedPointQuartic_transform v A B x y t (fun hz => hx (by simp [hz])) ht he]
    exact hi

end SelmerRank
