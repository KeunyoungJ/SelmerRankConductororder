import SelmerRank.CubicChartDiscriminant
import SelmerRank.TernaryCubicInvariantIdentity
import SelmerRank.TernaryCubicInvariantHomogeneous
import SelmerRank.MordellPolynomialRigidity
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Polynomial NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F]

theorem cubicSLChart_c4c6_nonsingular (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→F) (t : Fin 8→F) (hD : ternaryCubicDiscriminant a≠0) :
    let b := fun i=>MvPolynomial.eval t (cubicSLChart a i)
    ternaryCubic_c4 b=ternaryCubic_c4 a ∧ ternaryCubic_c6 b=ternaryCubic_c6 a := by
  let b (i : Fin 10) : F[X] := MvPolynomial.eval (fun j=>X*C (t j))
    (cubicSLChart (fun j=>C (a j)) i)
  let P := ternaryCubic_c4 b
  let Q := ternaryCubic_c6 b
  let d := (ternaryCubic_c4 a)^3-(ternaryCubic_c6 a)^2
  have hd : d≠0 := by
    intro hz
    apply hD
    rw [ternaryCubic_discriminant_invariants]
    change (-8:F)*d=0
    rw [hz,mul_zero]
  have he := cubicSLChart_discriminant_invariant v hInv (fun j=>C (a j)) (fun j=>X*C (t j))
  change ternaryCubicDiscriminant b=ternaryCubicDiscriminant (fun j=>C (a j)) at he
  rw [ternaryCubic_discriminant_invariants,ternaryCubic_discriminant_invariants,
    ←ternaryCubic_c4_map C,←ternaryCubic_c6_map C] at he
  have hPQ : P^3-Q^2=C d := by
    apply mul_left_cancel₀ (show (-8:F[X])≠0 by norm_num)
    rw [C_sub,C_pow,C_pow]
    exact he
  obtain ⟨hP,hQ⟩ := mordellPolynomial_constant P Q d hd hPQ
  have hmap (s : F) (i : Fin 10) : eval s (b i)=
      MvPolynomial.eval (fun j=>s*t j) (cubicSLChart a i) := by
    have h := cubicSLChart_eval_map (evalRingHom s) (fun j=>C (a j)) (fun j=>X*C (t j)) i
    change eval s (b i)=MvPolynomial.eval (fun j=>eval s (X*C (t j)))
      (cubicSLChart (fun j=>eval s (C (a j))) i) at h
    simpa only [eval_mul,eval_X,eval_C] using h
  have hb₀ : (fun i=>eval (0:F) (b i))=a := by
    funext i
    rw [hmap]
    simp only [zero_mul]
    exact cubicSLChart_zero_eval a i
  have hb₁ : (fun i=>eval (1:F) (b i))=fun i=>MvPolynomial.eval t (cubicSLChart a i) := by
    funext i
    rw [hmap]
    simp only [one_mul]
  have h₄ : eval 1 P=eval 0 P := by rw [hP,eval_C,eval_C]
  have h₆ : eval 1 Q=eval 0 Q := by rw [hQ,eval_C,eval_C]
  change (evalRingHom 1) (ternaryCubic_c4 b)=(evalRingHom 0) (ternaryCubic_c4 b) at h₄
  change (evalRingHom 1) (ternaryCubic_c6 b)=(evalRingHom 0) (ternaryCubic_c6 b) at h₆
  rw [ternaryCubic_c4_map,ternaryCubic_c4_map] at h₄
  rw [ternaryCubic_c6_map,ternaryCubic_c6_map] at h₆
  change ternaryCubic_c4 (fun i=>eval 1 (b i))=ternaryCubic_c4 (fun i=>eval 0 (b i)) at h₄
  change ternaryCubic_c6 (fun i=>eval 1 (b i))=ternaryCubic_c6 (fun i=>eval 0 (b i)) at h₆
  rw [hb₀,hb₁] at h₄ h₆
  exact ⟨h₄,h₆⟩

/-- Individual actual invariants are preserved over every ring.
The universal point is nonsingular, so polynomial Mordell rigidity
applies before specialization, including at singular residue arrivals. -/
theorem cubicSLChart_c4c6_invariant {R : Type} [CommRing R]
    (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→R) (t : Fin 8→R) :
    let b := fun i=>MvPolynomial.eval t (cubicSLChart a i)
    ternaryCubic_c4 b=ternaryCubic_c4 a ∧ ternaryCubic_c6 b=ternaryCubic_c6 a := by
  let U := MvPolynomial (Fin 8⊕Fin 10) ℤ
  let L := FractionRing U
  let x : Fin 10→U := fun i=>MvPolynomial.X (Sum.inr i)
  let s : Fin 8→U := fun i=>MvPolynomial.X (Sum.inl i)
  let y := fun i=>MvPolynomial.eval s (cubicSLChart x i)
  let φ := algebraMap U L
  have hD : ternaryCubicDiscriminant x≠0 := by
    intro hz
    let ψ : U→+*ℤ := MvPolynomial.eval₂Hom (Int.castRingHom ℤ)
      (Sum.elim 0 (ternaryCubicWeierstrass (1:ℤ) 0))
    have hψx : (fun i=>ψ (x i))=ternaryCubicWeierstrass (1:ℤ) 0 :=
      funext fun i=>MvPolynomial.eval₂Hom_X' _ _ _
    have h := congrArg ψ hz
    rw [ternaryCubicDiscriminant_map,hψx,map_zero,ternaryCubicWeierstrass_discriminant] at h
    norm_num at h
  have hD' : ternaryCubicDiscriminant (fun i=>φ (x i))≠0 := by
    rw [←ternaryCubicDiscriminant_map]
    exact fun hz=>hD ((IsFractionRing.injective U L) (hz.trans (map_zero φ).symm))
  have he := cubicSLChart_c4c6_nonsingular v hInv (fun i=>φ (x i)) (fun j=>φ (s j)) hD'
  have hy (i : Fin 10) : φ (y i)=MvPolynomial.eval (fun j=>φ (s j)) (cubicSLChart (fun j=>φ (x j)) i) :=
    cubicSLChart_eval_map φ x s i
  have h₄ : ternaryCubic_c4 y=ternaryCubic_c4 x := by
    apply IsFractionRing.injective U L
    rw [ternaryCubic_c4_map,ternaryCubic_c4_map]
    exact congrArg ternaryCubic_c4 (funext hy) |>.trans he.1
  have h₆ : ternaryCubic_c6 y=ternaryCubic_c6 x := by
    apply IsFractionRing.injective U L
    rw [ternaryCubic_c6_map,ternaryCubic_c6_map]
    exact congrArg ternaryCubic_c6 (funext hy) |>.trans he.2
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim t a)
  have hψx : (fun i=>ψ (x i))=a := funext fun i=>MvPolynomial.eval₂Hom_X' _ _ _
  have hψs : (fun i=>ψ (s i))=t := funext fun i=>MvPolynomial.eval₂Hom_X' _ _ _
  have hψy (i : Fin 10) : ψ (y i)=MvPolynomial.eval t (cubicSLChart a i) := by
    rw [show ψ (y i)=_ from cubicSLChart_eval_map ψ x s i,hψx,hψs]
  have hh₄ := congrArg ψ h₄
  have hh₆ := congrArg ψ h₆
  rw [ternaryCubic_c4_map,ternaryCubic_c4_map,hψx] at hh₄
  rw [ternaryCubic_c6_map,ternaryCubic_c6_map,hψx] at hh₆
  simp_rw [hψy] at hh₄ hh₆
  exact ⟨hh₄,hh₆⟩

theorem ternaryCubicExplicitInvariant_eval {R : Type} [CommRing R] (a : Fin 10→R) :
    ternaryCubicExplicitInvariantPair.evalA a=-27*ternaryCubic_c4 a ∧
      ternaryCubicExplicitInvariantPair.evalB a=-54*ternaryCubic_c6 a := by
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom R) a
  have hx : (fun i=>ψ (MvPolynomial.X i))=a := funext fun i=>MvPolynomial.eval₂Hom_X' _ _ _
  constructor
  · unfold IntegralInvariantDiscriminant.evalA
    rw [←MvPolynomial.eval₂_eq_eval_map]
    change ψ (-27*ternaryCubic_c4 MvPolynomial.X)=_
    rw [map_mul,map_neg,map_ofNat,ternaryCubic_c4_map,hx]
  · unfold IntegralInvariantDiscriminant.evalB
    rw [←MvPolynomial.eval₂_eq_eval_map]
    change ψ (-54*ternaryCubic_c6 MvPolynomial.X)=_
    rw [map_mul,map_neg,map_ofNat,ternaryCubic_c6_map,hx]

theorem cubicSLChart_invariant {R : Type} [CommRing R]
    (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→R) (t : Fin 8→R) :
    let b := fun i=>MvPolynomial.eval t (cubicSLChart a i)
    ternaryCubicExplicitInvariantPair.evalA b=ternaryCubicExplicitInvariantPair.evalA a ∧
      ternaryCubicExplicitInvariantPair.evalB b=ternaryCubicExplicitInvariantPair.evalB a := by
  let b := fun i=>MvPolynomial.eval t (cubicSLChart a i)
  have he := cubicSLChart_c4c6_invariant v hInv a t
  change ternaryCubicExplicitInvariantPair.evalA b=ternaryCubicExplicitInvariantPair.evalA a ∧
    ternaryCubicExplicitInvariantPair.evalB b=ternaryCubicExplicitInvariantPair.evalB a
  rw [(ternaryCubicExplicitInvariant_eval b).1,(ternaryCubicExplicitInvariant_eval a).1,
    (ternaryCubicExplicitInvariant_eval b).2,(ternaryCubicExplicitInvariant_eval a).2,he.1,he.2]
  exact ⟨rfl,rfl⟩

end SelmerRank
