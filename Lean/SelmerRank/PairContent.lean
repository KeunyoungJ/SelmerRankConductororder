import SelmerRank.PairSieveMoment
import Mathlib.NumberTheory.NumberField.ClassNumber

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev IntegralContent (K : Type) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

def chosenContent (c : ClassGroup (𝓞 K)) : IntegralContent K :=
  (ClassGroup.mk0_surjective c).choose

theorem chosenContent_class (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (chosenContent c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

def contentClass (p : Pair K) : ClassGroup (𝓞 K) :=
  ClassGroup.mk K (Units.mk0 (contentIdeal p) (contentIdeal_ne_zero p))

theorem contentIdeal_twistSq (u : Kˣ) (p : Pair K) :
    contentIdeal (twistPair (u^2) p) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (u:K) * contentIdeal p := by
  have hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K) ≠ 0 := by
    simp [u.ne_zero]
  conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' _
    (contentIdeal_ne_zero (twistPair (u^2) p))]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' _
    (mul_ne_zero hn (contentIdeal_ne_zero p))]
  apply finprod_congr
  intro v
  rw [FractionalIdeal.count_mul _ _ hn (contentIdeal_ne_zero p),contentIdeal_count,
    contentIdeal_count,← ordPrime_eq_count,contentOrder_twistPair_sq,add_comm]

theorem contentClass_invariant (p q : Pair K) (h : (scale K 2).r p q) :
    contentClass p = contentClass q := by
  obtain ⟨u,rfl⟩ := scale_eq_twistPair h
  unfold contentClass
  have hEq : Units.mk0 (contentIdeal (twistPair (u^2) p)) (contentIdeal_ne_zero _) =
    toPrincipalIdeal (𝓞 K) K u * Units.mk0 (contentIdeal p) (contentIdeal_ne_zero p) := by
    apply Units.ext
    rw [Units.val_mul,coe_toPrincipalIdeal,Units.val_mk0,Units.val_mk0]
    exact contentIdeal_twistSq u p
  rw [hEq,map_mul]
  have hp : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K u) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨u,coe_toPrincipalIdeal u⟩
  rw [hp,one_mul]

def classContent (E : IsoClass K) : ClassGroup (𝓞 K) :=
  Quotient.lift contentClass contentClass_invariant E

/-- Every class has a short model with the chosen integral content. -/
theorem classContent_representative (E : IsoClass K) :
    ∃ p : Pair K, Quotient.mk (scale K 2) p = E ∧
      contentIdeal p = ((chosenContent (classContent E)).val : NFFractionalIdeal K) := by
  let p := E.out
  let I := Units.mk0 (contentIdeal p) (contentIdeal_ne_zero p)
  let a := chosenContent (classContent E)
  let J := FractionalIdeal.mk0 K a
  have hcl : ClassGroup.mk K J = ClassGroup.mk K I := by
    rw [ClassGroup.mk_mk0,chosenContent_class]
    change classContent E = contentClass E.out
    exact congrArg classContent (Quotient.out_eq E).symm
  have h : ClassGroup.mk K (J * I⁻¹) = 1 := by
    rw [map_mul,map_inv,hcl,mul_inv_cancel]
  obtain ⟨u,hu⟩ := (FractionalIdeal.isPrincipal_iff ((J*I⁻¹ : (NFFractionalIdeal K)ˣ):NFFractionalIdeal K)).mp
    ((ClassGroup.mk_eq_one_iff).mp h)
  have hun : u ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hu
    exact (J*I⁻¹).ne_zero hu
  let z := Units.mk0 u hun
  refine ⟨twistPair (z^2) p,?_,?_⟩
  · trans Quotient.mk (scale K 2) p
    · apply Quotient.sound
      exact (scale K 2).iseqv.symm ⟨z,by simp [twistPair,← pow_mul],by simp [twistPair,← pow_mul]⟩
    · exact Quotient.out_eq E
  · rw [contentIdeal_twistSq]
    change _ = J.val
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ u * contentIdeal p = J.val
    rw [← hu,Units.val_mul,Units.val_inv_eq_inv_val]
    change J.val * (contentIdeal p)⁻¹ * contentIdeal p = J.val
    rw [mul_assoc,inv_mul_cancel₀ (contentIdeal_ne_zero p),mul_one]

/-- Two representatives with exactly the same content differ by an integral unit. -/
theorem unit_of_same_content (p q : Pair K) (h : (scale K 2).r p q)
    (he : contentIdeal p = contentIdeal q) :
    ∃ u : (𝓞 K)ˣ, q = twistPair ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u)^2) p := by
  obtain ⟨z,rfl⟩ := scale_eq_twistPair h
  rw [contentIdeal_twistSq] at he
  have he' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z:K) = 1 := by
    apply mul_right_cancel₀ (contentIdeal_ne_zero p)
    simpa using he.symm
  have hOne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (1:K) = 1 := map_one _
  rw [← hOne] at he'
  obtain ⟨u,hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp he'.symm
  refine ⟨u,?_⟩
  have hu' : Units.map (algebraMap (𝓞 K) K).toMonoidHom u = z := by
    apply Units.ext
    change algebraMap (𝓞 K) K (u:𝓞 K) = (z:K)
    simpa [Units.smul_def,Algebra.smul_def] using hu
  rw [hu']

def pairHeightAt (a : IntegralContent K) (p : Pair K) : ℝ :=
  archHeight p / (a.val.absNorm:ℝ)^12

theorem pairHeightAt_eq (a c : IntegralContent K) (p : Pair K)
    (h : contentIdeal p = (↑a.val : NFFractionalIdeal K) * (↑c.val : NFFractionalIdeal K)) :
    pairHeightAt a p = (c.val.absNorm:ℝ)^12 * correctedHeight (Quotient.mk (scale K 2) p) := by
  have ha : (a.val.absNorm:ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors a)
  have hc : (c.val.absNorm:ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors c)
  rw [correctedHeight_eq_contentIdeal,h,map_mul,FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,zpow_neg,pairHeightAt]
  change archHeight p / (a.val.absNorm:ℝ)^12 = (c.val.absNorm:ℝ)^12 *
    (archHeight p * (((a.val.absNorm:ℝ)*(c.val.absNorm:ℝ))^(12:ℕ))⁻¹)
  rw [mul_pow]
  field_simp

end SelmerRank
