import SelmerRank.HigherKramerConjugation
import SelmerRank.LocalPolynomialLift

/-! A simple residue root in a nonsplit quadratic residue extension
lifts by a two-coordinate polynomial system over the base valuation ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MvPolynomial Matrix IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def kramerLiftPoly (a b c d : A) : Fin 2 → MvPolynomial (Fin 2) A :=
  ![C b * (X 0 ^ 3 + C 3 * C a * X 0 * X 1 ^ 2) + C c * (X 0 ^ 2 + C a * X 1 ^ 2) + C d * X 0,
    C b * (C 3 * X 0 ^ 2 * X 1 + C a * X 1 ^ 3) + C c * (C 2 * X 0 * X 1) + C d * X 1]

theorem kramer_lift_jacobian (a b c d x y : A) :
    let p := kramerLiftPoly v a b c d
    let u := 3 * φ b * ((φ x)^2 + φ a * (φ y)^2) + 2 * φ c * φ x + φ d
    let z := 6 * φ b * φ x * φ y + 2 * φ c * φ y
    (Matrix.of fun i j => eval (φ ∘ ![x,y]) (pderiv j (MvPolynomial.map φ (p i)))).det =
      u^2 - φ a * z^2 := by
  dsimp only
  rw [Matrix.det_fin_two]
  simp [kramerLiftPoly]
  simp only [map_ofNat]
  ring

theorem kramer_lift_equation {T : Type} [Field T] (g : A →+* T) (a b c d x y : A) (r : T)
    (hr : r^2 = g a) :
    let p := kramerLiftPoly v a b c d
    let z := g x + g y*r
    g (eval ![x,y] (p 0)) + g (eval ![x,y] (p 1))*r = g b * z^3 + g c * z^2 + g d * z := by
  dsimp only
  simp [kramerLiftPoly]
  simp only [map_ofNat]
  rw [←hr]
  ring

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)
local notation "T" => IsLocalRing.ResidueField B
local notation "g" => kramerResidueMap v d h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "f" => kramerIntegralMap v d h B hB

include hB in
theorem kramer_lift_simple (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a))
    (b c u : A) (S : B) (z : T)
    (he : (g) (φ b)*z^3 + (g) (φ c)*z^2 + (g) (φ u)*z = ψ S)
    (ht : 3*(g) (φ b)*z^2 + 2*(g) (φ c)*z + (g) (φ u) ≠ 0) :
    ∃ Z : B, ψ Z = z ∧
      (f) b * Z^3 + (f) c * Z^2 + (f) u * Z = S := by
  let R : B := ⟨r,kramer_root_integral v d h B hB a ha⟩
  let γ := (g).comp φ
  have hR : R^2 = (f) a := Subtype.ext ((quadraticRoot_sq d h).trans (congrArg i ha.symm))
  have hγ : (ψ R)^2 = γ a := by rw [←map_pow,hR]; rfl
  obtain ⟨x,y,hz⟩ := kramer_residue_onto v d h B hB a ha hn z
  change z = γ x + γ y * ψ R at hz
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  obtain ⟨p,q,hS,_⟩ := hilbert_coordinates d h σ hσ S.val
  obtain ⟨hp,hq⟩ := kramer_basis_integral v d h B hB a ha hn p q (hS ▸ S.property)
  let P : A := ⟨p,hp⟩
  let Q : A := ⟨q,hq⟩
  have hS' : S = (f) P + (f) Q * R := Subtype.ext hS
  let poly := kramerLiftPoly v a b c u
  have herr : ∀ j : Fin 2, ![P,Q] j - eval ![x,y] (poly j) ∈ localResidueIdeal v 1 := by
    have h₁ := kramer_lift_equation v γ a b c u x y (ψ R) hγ
    rw [hS',map_add,map_mul,hz] at he
    change γ b * (γ x + γ y * ψ R)^3 + γ c * (γ x + γ y * ψ R)^2 + γ u * (γ x + γ y * ψ R) = γ P + γ Q * ψ R at he
    have h₂ : γ (P-eval ![x,y] (poly 0)) + γ (Q-eval ![x,y] (poly 1))*ψ R = 0 := by
      rw [map_sub,map_sub]
      change γ P - γ (eval ![x,y] (kramerLiftPoly v a b c u 0)) +
        (γ Q - γ (eval ![x,y] (kramerLiftPoly v a b c u 1)))*ψ R = 0
      linear_combination -he - h₁
    have hh := kramer_residue_linear v d h B hB a hn hγ (φ (P-eval ![x,y] (poly 0))) (φ (Q-eval ![x,y] (poly 1))) h₂
    intro j
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    fin_cases j
    · exact hh.1
    · exact hh.2
  have hjac : (Matrix.of fun (l j : Fin 2) => eval (φ ∘ ![x,y]) (pderiv j (MvPolynomial.map φ (poly l)))).det ≠ 0 := by
    unfold poly
    rw [kramer_lift_jacobian]
    let U₁ := 3 * φ b * ((φ x)^2 + φ a * (φ y)^2) + 2 * φ c * φ x + φ u
    let Y := 6 * φ b * φ x * φ y + 2 * φ c * φ y
    change U₁^2 - φ a * Y^2 ≠ 0
    intro ho
    have hy : Y = 0 := by
      by_contra hd
      exact hn ⟨U₁/Y,by
        rw [←pow_two,div_pow,eq_comm,div_eq_iff (pow_ne_zero _ hd)]
        exact (sub_eq_zero.mp ho)⟩
    have hx : U₁ = 0 := by rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at ho; exact sq_eq_zero_iff.mp ho
    apply ht
    have he' : (g) U₁ + (g) Y * ψ R = 0 := by rw [hx,hy,map_zero,zero_mul,add_zero]
    unfold U₁ Y at he'
    rw [hz]
    simp only [map_add,map_mul,map_pow,map_ofNat] at he'
    have hr' : (g) (φ a) = (ψ R)^2 := hγ.symm
    rw [hr'] at he'
    dsimp only [γ,RingHom.comp_apply]
    linear_combination he'
  obtain ⟨m,hm,hf⟩ := regularPolynomial_local_lift v poly ![x,y] ![P,Q] herr hjac
  have hq' (j : Fin 2) : φ (m j) = φ (![x,y] j) := by
    have he' := hm j
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at he'
    exact he'
  refine ⟨(f) (m 0) + (f) (m 1)*R,?_,?_⟩
  · rw [map_add,map_mul,hz]
    change γ (m 0) + γ (m 1) * ψ R = _
    simp [γ,hq',RingHom.comp_apply]
  · apply Subtype.ext
    let j := (i).comp (A).subtype
    have hr : r^2 = j a := (quadraticRoot_sq d h).trans (congrArg i ha.symm)
    have ht' := kramer_lift_equation v j a b c u (m 0) (m 1) r hr
    dsimp only at ht'
    rw [show ![m 0,m 1] = m by ext z; fin_cases z <;> rfl,hf,hf] at ht'
    exact ht'.symm.trans hS.symm

end SelmerRank.HigherRecord

