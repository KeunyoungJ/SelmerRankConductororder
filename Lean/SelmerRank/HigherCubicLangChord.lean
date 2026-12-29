import SelmerRank.HigherCubicLangPolynomial
import SelmerRank.CubicArchStabilizerCard

/-! A common root in the Frobenius polynomial argument gives a secant
or tangent with prescribed third abscissa, without any multiplicity
condition on the two polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Polynomial SelmerRank.CubicFlex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "q" => Fintype.card k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

theorem lang_chord_equations (A B : k) (u x : L) (h : q % 2 = 1)
    (hh : eval x (langH A B u) = 0) (hk : eval x (langK A B u) = 0) :
    let y := rhs (φ A) (φ B) x
    let z := σ x
    y * (1+y^(q/2))^2 = (x+z+u)*(x-z)^2 ∧
      (x*z-φ A)^2 - 4*φ B*(x+z) - 2*u*((x+z)*(x*z+φ A)+2*φ B) +
      u^2*(z-x)^2 = 0 := by
  intro y z
  have he : y^q = rhs (φ A) (φ B) z := by
    change σ (x^3+φ A*x+φ B) = (σ x)^3 + φ A*σ x + φ B
    rw [map_add,map_add,map_mul,map_pow,(σ).commutes,(σ).commutes]
  simp [langH,langK,langC,langD,langRhs] at hh hk
  change (x+z)*(x*z+φ A)+2*φ B - u*(z-x)^2 + 2*y^(q/2+1) = 0 at hh
  refine ⟨?_,hk⟩
  have hpow : y^q = (y^(q/2))^2*y := by rw [←pow_mul,←pow_succ]; congr 1; omega
  rw [show y*(1+y^(q/2))^2 = y + 2*y^(q/2+1)+y^q by
    rw [hpow,pow_succ]
    ring,he]
  unfold y rhs at *
  linear_combination hh

omit [Fintype k] in
theorem lang_tangent_equation (A B u x : L) (h :
    (x*x-A)^2 - 4*B*(x+x) - 2*u*((x+x)*(x*x+A)+2*B) + u^2*(x-x)^2 = 0) :
    (3*x^2+A)^2 = 4*rhs A B x*(2*x+u) := by
  unfold rhs
  linear_combination h

omit [Fintype k] in
theorem lang_secant_equation (A B u x y z w m : L)
    (hx : y^2 = rhs A B x) (hz : w^2 = rhs A B z)
    (h₁ : m^2=x+z+u) (h₂ : w=m*(x-z)-y) (hne : x ≠ z) :
    2*m*y-(3*x^2+A)+(x-z)*(x-u) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold rhs at hx hz
  linear_combination hx - hz + (x-z)^2*h₁ + (w + m*(x-z)-y)*h₂

theorem lang_chord_exists (A B : k) (u : L) (h₂ : (2:L) ≠ 0)
    (h : q % 2 = 1)
    (hs : ∀ x : L, rhs (φ A) (φ B) x = 0 → 3*x^2+φ A ≠ 0) :
    ∃ x y m : L, y^2 = rhs (φ A) (φ B) x ∧
      m^2 = x + σ x + u ∧ σ y = m*(x-σ x)-y ∧
      2*m*y-(3*x^2+φ A)+(x-σ x)*(x-u) = 0 := by
  obtain ⟨x,hh,hk⟩ := lang_root A B u h
  obtain ⟨he,hf⟩ := lang_chord_equations A B u x h hh hk
  let r := rhs (φ A) (φ B) x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 2)
  have hz : (σ y)^2 = rhs (φ A) (φ B) (σ x) := by
    rw [←map_pow,hy]
    unfold r rhs
    rw [map_add,map_add,map_mul,map_pow,(σ).commutes,(σ).commutes]
  have hy' : σ y = y * r^(q/2) := by
    change y^q = _
    rw [←hy,←pow_mul,←pow_succ']
    congr 1
    omega
  by_cases hn : x = σ x
  · rw [←hn] at he hf
    have ht := lang_tangent_equation (φ A) (φ B) u x hf
    have hr : r ≠ 0 := by
      intro e
      rw [show rhs (φ A) (φ B) x = 0 from e,mul_zero,zero_mul] at ht
      exact hs x e (sq_eq_zero_iff.mp ht)
    have hy₀ : y ≠ 0 := fun e => hr (by rw [←hy,e,zero_pow (by decide)])
    change r*(1+r^(q/2))^2 = (x+x+u)*(x-x)^2 at he
    rw [sub_self,zero_pow (by decide),mul_zero] at he
    have h₀ := sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hr)
    have h₁ : r^(q/2) = -1 := by linear_combination h₀
    let m := (3*x^2+φ A)/(2*y)
    refine ⟨x,y,m,hy,?_,?_,?_⟩
    · rw [←hn]
      unfold m
      field_simp
      rw [hy]
      unfold r
      linear_combination ht
    · rw [←hn,sub_self,mul_zero,zero_sub,hy',h₁,mul_neg_one]
    · rw [←hn,sub_self,zero_mul,add_zero]
      unfold m
      field_simp
      rw [sub_self,mul_zero]
  let m := (y+σ y)/(x-σ x)
  have hm : m^2 = x+σ x+u := by
    unfold m
    rw [hy',show y+y*r^(q/2)=y*(1+r^(q/2)) by ring,div_pow,mul_pow,hy]
    exact (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hn))).mpr he
  have h' : σ y = m*(x-σ x)-y := by
    unfold m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn),add_sub_cancel_left]
  exact ⟨x,y,m,hy,hm,h',lang_secant_equation _ _ _ _ _ _ _ _ hy hz hm h' hn⟩


end SelmerRank.HigherRecord
