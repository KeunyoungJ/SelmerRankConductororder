import SelmerRank.PrimitiveModel
import Mathlib.Combinatorics.Nullstellensatz

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem primeNorm_gt_one (v : FinitePrime K) : 1 < primeNorm v := by
  apply lt_of_le_of_ne (primeNorm_one_le v)
  intro h
  have he : v.asIdeal.absNorm = 1 := by unfold primeNorm at h; exact_mod_cast h.symm
  exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp he)

omit [NumberField K] in
theorem polynomial_grid_card {n : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ≠ 0)
    (S : Finset K) (hs : ∀ x : Fin n → K, (∀ i, x i ∈ S) → MvPolynomial.eval x f = 0) :
    S.card ≤ f.totalDegree := by
  by_contra! h
  exact hf (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f (fun _ => S)
    (fun i => (MvPolynomial.degreeOf_le_totalDegree f i).trans_lt h) hs)

/-- All members of a finite set of elements integral at v have a common
denominator outside v. This uses the localization of the ring of integers. -/
theorem integral_common_denominator {ι : Type} (v : FinitePrime K) (S : Finset ι)
    (t : ι → K) (ht : ∀ x ∈ S, v.valuation K (t x) ≤ 1) :
    ∃ d : 𝓞 K, d ∉ v.asIdeal ∧
      ∀ x ∈ S, ∃ z : 𝓞 K, t x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp⟩
  | @insert a S ha ih =>
    obtain ⟨d,hd,hS⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    obtain ⟨b,e,hbe⟩ := v.exists_primeCompl_mul_eq_of_integer (t a) (ht a (Finset.mem_insert_self _ _))
    refine ⟨d * e,fun h => (v.isPrime.mem_or_mem h).elim hd e.property,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨b*d,?_⟩
      rw [map_mul,map_mul, mul_comm (algebraMap (𝓞 K) K d),← mul_assoc,hbe]
    · obtain ⟨z,hz⟩ := hS x hx
      exact ⟨z*e,by rw [map_mul,map_mul,← mul_assoc,hz]⟩

/-- A finite collection of integral elements can be partitioned into at
most N(v)^a bins whose pairwise differences have order at least a. -/
theorem integral_residue_bins {ι : Type} (v : FinitePrime K) (S : Finset ι)
    (t : ι → K) (ht : ∀ x ∈ S, v.valuation K (t x) ≤ 1) (a : ℕ) :
    ∃ b : ι → (𝓞 K ⧸ v.asIdeal^a), ∀ x ∈ S, ∀ y ∈ S, b x = b y →
      v.valuation K (t x-t y) ≤ WithZero.exp (-(a:ℤ)) := by
  obtain ⟨d,hd,hS⟩ := integral_common_denominator v S t ht
  let z (x : ι) : 𝓞 K := if hx : x ∈ S then (hS x hx).choose else 0
  have hz (x : ι) (hx : x ∈ S) : t x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K (z x) := by
    simpa [z,hx] using (hS x hx).choose_spec
  refine ⟨fun x => Ideal.Quotient.mk _ (z x),?_⟩
  intro x hx y hy he
  have hh := (v.intValuation_le_pow_iff_mem (z x - z y) a).mpr (Ideal.Quotient.eq.mp he)
  rw [← v.valuation_of_algebraMap (K := K)] at hh
  change v.valuation K (algebraMap (𝓞 K) K (z x-z y)) ≤ _ at hh
  rw [map_sub,← hz x hx,← hz y hy,← sub_mul,map_mul,
    v.valuation_eq_one_iff_notMem.mpr hd,mul_one] at hh
  exact hh

theorem primePowerQuotient_card (v : FinitePrime K) (a : ℕ) :
    Nat.card (𝓞 K ⧸ v.asIdeal^a) = v.asIdeal.absNorm^a := by
  rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem primePowerQuotient_finite (v : FinitePrime K) (a : ℕ) :
    Finite (𝓞 K ⧸ v.asIdeal^a) := by
  apply Nat.finite_of_card_ne_zero
  rw [primePowerQuotient_card]
  exact pow_ne_zero _ (by
    have h := primeNorm_pos v
    unfold primeNorm at h
    exact_mod_cast h.ne')

/-- Interpolation applied to the residue bins on a fixed valuation shell. -/
theorem shell_card_le (v : FinitePrime K) {n : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f ≠ 0) (S : Finset K) (t : K → K)
    (ht : ∀ x ∈ S, v.valuation K (t x) ≤ 1) (a : ℕ)
    (hsep : ∀ x : Fin n → K, (∀ i, x i ∈ S) →
      (∀ i j, v.valuation K (t (x i)-t (x j)) ≤ WithZero.exp (-(a:ℤ))) →
      MvPolynomial.eval x f = 0) :
    S.card ≤ f.totalDegree * v.asIdeal.absNorm^a := by
  obtain ⟨b,hb⟩ := integral_residue_bins v S t ht a
  let := primePowerQuotient_finite v a
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal^a)
  have h := Finset.card_le_mul_card_image_of_maps_to (f := b) (t := Finset.univ)
    (fun x (_ : x ∈ S) => Finset.mem_univ (b x)) f.totalDegree (by
      intro c hc
      apply polynomial_grid_card hf
      intro x hx
      apply hsep x (fun i => (Finset.mem_filter.mp (hx i)).1)
      intro i j
      exact hb _ (Finset.mem_filter.mp (hx i)).1 _ (Finset.mem_filter.mp (hx j)).1
        ((Finset.mem_filter.mp (hx i)).2.trans (Finset.mem_filter.mp (hx j)).2.symm))
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,primePowerQuotient_card] at h
  exact h

theorem finitePlace_le_pow_of_valuation_le (v : FinitePrime K) (x : K) (a : ℤ)
    (h : v.valuation K x ≤ WithZero.exp (-a)) :
    NumberField.FinitePlace.mk v x ≤ primeNorm v ^ (-a) := by
  by_cases hx : x = 0
  · simp [hx, zpow_nonneg (primeNorm_pos v).le]
  · rw [valuation_eq_exp_coeffOrder v hx,WithZero.exp_le_exp] at h
    rw [finitePlace_eq_zpow v hx]
    exact zpow_le_zpow_right₀ (primeNorm_one_le v) h

end SelmerRank
