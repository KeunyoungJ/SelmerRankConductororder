import SelmerRank.HigherKramerGeneralPolynomial


/-! A common root in the Frobenius polynomial argument gives a secant
or tangent with prescribed third abscissa, without any multiplicity
condition on the two polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "q" => Fintype.card k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

def oddRhs {F : Type} [Field F] (J A B x : F) : F := x^3 + J*x^2 + A*x+B

theorem oddLang_chord_equations (J A B : k) (u x : L) (h : q % 2 = 1)
    (hh : eval x (oddLangH J A B u) = 0) (hk : eval x (oddLangK J A B u) = 0) :
    let y := oddRhs (φ J) (φ A) (φ B) x
    let z := σ x
    y * (1+y^(q/2))^2 = (x+z+φ J+u)*(x-z)^2 ∧
      (x*z-φ A)^2 - 4*φ B*(x+z+φ J) - 2*u*((x+z)*(x*z+φ A)+2*φ B+2*φ J*x*z) +
      u^2*(z-x)^2 = 0 := by
  intro y z
  have he : y^q = oddRhs (φ J) (φ A) (φ B) z := by
    change σ (x^3+φ J*x^2+φ A*x+φ B) = (σ x)^3 + φ J*(σ x)^2 + φ A*σ x + φ B
    simp only [map_add,map_mul,map_pow,(σ).commutes]
  simp [oddLangH,oddLangK,oddLangC,langD,oddLangRhs] at hh hk
  change (x+z)*(x*z+φ A)+2*φ B+2*φ J*x*z - u*(z-x)^2 + 2*y^(q/2+1) = 0 at hh
  refine ⟨?_,hk⟩
  have hpow : y^q = (y^(q/2))^2*y := by rw [←pow_mul,←pow_succ]; congr 1; omega
  rw [show y*(1+y^(q/2))^2 = y + 2*y^(q/2+1)+y^q by
    rw [hpow,pow_succ]
    ring,he]
  unfold y oddRhs at *
  linear_combination hh

omit [Fintype k] in
theorem oddLang_tangent_equation (J : k) (A B u x : L) (h :
    (x*x-A)^2 - 4*B*(x+x+φ J) - 2*u*((x+x)*(x*x+A)+2*B+2*φ J*x*x) + u^2*(x-x)^2 = 0) :
    (3*x^2+2*φ J*x+A)^2 = 4*oddRhs (φ J) A B x*(2*x+φ J+u) := by
  unfold oddRhs
  linear_combination h

omit [Fintype k] in
theorem oddLang_secant_equation (J : k) (A B u x y z w m : L)
    (hx : y^2 = oddRhs (φ J) A B x) (hz : w^2 = oddRhs (φ J) A B z)
    (h₁ : m^2=x+z+φ J+u) (h₂ : w=m*(x-z)-y) (hne : x ≠ z) :
    2*m*y-(3*x^2+2*φ J*x+A)+(x-z)*(x-u) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold oddRhs at hx hz
  linear_combination hx - hz + (x-z)^2*h₁ + (w + m*(x-z)-y)*h₂

theorem oddLang_chord_exists (J A B : k) (u : L) (h₂ : (2:L) ≠ 0)
    (h : q % 2 = 1)
    (hs : ∀ x : L, oddRhs (φ J) (φ A) (φ B) x = 0 → 3*x^2+2*φ J*x+φ A ≠ 0) :
    ∃ x y m : L, y^2 = oddRhs (φ J) (φ A) (φ B) x ∧
      m^2 = x + σ x + φ J + u ∧ σ y = m*(x-σ x)-y ∧
      2*m*y-(3*x^2+2*φ J*x+φ A)+(x-σ x)*(x-u) = 0 := by
  obtain ⟨x,hh,hk⟩ := oddLang_root J A B u h
  obtain ⟨he,hf⟩ := oddLang_chord_equations J A B u x h hh hk
  let r := oddRhs (φ J) (φ A) (φ B) x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 2)
  have hz : (σ y)^2 = oddRhs (φ J) (φ A) (φ B) (σ x) := by
    rw [←map_pow,hy]
    unfold r oddRhs
    simp only [map_add,map_mul,map_pow,(σ).commutes]
  have hy' : σ y = y * r^(q/2) := by
    change y^q = _
    rw [←hy,←pow_mul,←pow_succ']
    congr 1
    omega
  by_cases hn : x = σ x
  · rw [←hn] at he hf
    have ht := oddLang_tangent_equation J (φ A) (φ B) u x hf
    have hr : r ≠ 0 := by
      intro e
      rw [show oddRhs (φ J) (φ A) (φ B) x = 0 from e,mul_zero,zero_mul] at ht
      exact hs x e (sq_eq_zero_iff.mp ht)
    have hy₀ : y ≠ 0 := fun e => hr (by rw [←hy,e,zero_pow (by decide)])
    change r*(1+r^(q/2))^2 = (x+x+φ J+u)*(x-x)^2 at he
    rw [sub_self,zero_pow (by decide),mul_zero] at he
    have h₀ := sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hr)
    have h₁ : r^(q/2) = -1 := by linear_combination h₀
    let m := (3*x^2+2*φ J*x+φ A)/(2*y)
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
  have hm : m^2 = x+σ x+φ J+u := by
    unfold m
    rw [hy',show y+y*r^(q/2)=y*(1+r^(q/2)) by ring,div_pow,mul_pow,hy]
    exact (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hn))).mpr he
  have h' : σ y = m*(x-σ x)-y := by
    unfold m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn),add_sub_cancel_left]
  exact ⟨x,y,m,hy,hm,h',oddLang_secant_equation J _ _ _ _ _ _ _ _ hy hz hm h' hn⟩


end SelmerRank.HigherRecord

