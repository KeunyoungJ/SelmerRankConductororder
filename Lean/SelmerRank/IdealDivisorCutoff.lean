import SelmerRank.RepresentationSieveExponents
import SelmerRank.SieveIndices

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem small_prime_factor_divisor (L : ℝ) (hL : 1 ≤ L) (xs : List (FinitePrime K))
    (hx : ∀ v ∈ xs, primeNorm v ≤ L) (hprod : L < (xs.map primeNorm).prod) :
    ∃ ys : List (FinitePrime K), ys.Sublist xs ∧ L < (ys.map primeNorm).prod ∧
      (ys.map primeNorm).prod ≤ L^2 := by
  induction xs with
  | nil => simp at hprod; linarith
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, primeNorm y ≤ L := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    by_cases ht : L < (xs.map primeNorm).prod
    · obtain ⟨ys,hy,hy',hy''⟩ := ih hxs ht
      exact ⟨ys,hy.cons x,hy',hy''⟩
    · refine ⟨x::xs,List.Sublist.refl _,hprod,?_⟩
      rw [List.map_cons,List.prod_cons,pow_two]
      apply mul_le_mul (hx x (List.mem_cons_self)) (le_of_not_gt ht) _ (zero_le_one.trans hL)
      apply List.prod_nonneg
      intro q hq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
      exact (primeNorm_pos v).le

theorem ideal_list_norm (xs : List (FinitePrime K)) :
    (((xs.map fun v : FinitePrime K => v.asIdeal).prod).absNorm:ℝ) = (xs.map primeNorm).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [primeNorm,map_mul,ih]

omit [NumberField K] in
theorem ideal_prime_list (S : Finset (FinitePrime K)) (f : FinitePrime K → ℕ) :
    ∃ xs : List (FinitePrime K), (∀ v ∈ xs, v ∈ S ∧ 0 < f v) ∧
      (xs.map fun v : FinitePrime K => v.asIdeal).prod = ∏ v ∈ S, v.asIdeal^f v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert v S hv ih =>
    obtain ⟨xs,hxs,he⟩ := ih
    refine ⟨List.replicate (f v) v ++ xs,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · obtain ⟨h₁,h₂⟩ := List.mem_replicate.mp hw
        subst w
        exact ⟨Finset.mem_insert_self _ _,Nat.pos_of_ne_zero h₁⟩
      · exact ⟨Finset.mem_insert_of_mem (hxs w hw).1,(hxs w hw).2⟩
    · rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,he,Finset.prod_insert hv]

theorem integralIdeal_divisor_cutoff (I : NonzeroIntegralIdeal K) (L : ℝ) (hL : 1 ≤ L)
    (hN : L < (I.val.absNorm:ℝ))
    (hsmall : ∀ v ∈ idealPrimeSupport I, primeNorm v ≤ L) :
    ∃ J : Ideal (𝓞 K), J ∣ I.val ∧ L < (J.absNorm:ℝ) ∧ (J.absNorm:ℝ) ≤ L^2 := by
  have hI : I.val = idealOfOrders (idealPrimeMultiplicity I) := (Ideal.finprod_heightOneSpectrum_factorization I.property).symm
  rw [idealOfOrders_eq_prod _ (idealPrimeSupport I) (fun v hv => by simpa using hv)] at hI
  obtain ⟨xs,hxs,he⟩ := ideal_prime_list (idealPrimeSupport I) (idealPrimeMultiplicity I)
  have hprod : L < (xs.map primeNorm).prod := by rw [← ideal_list_norm,he,← hI]; exact hN
  obtain ⟨ys,hy,hy',hy''⟩ := small_prime_factor_divisor (K:=K) L hL xs (fun v hv => hsmall v (hxs v hv).1) hprod
  refine ⟨(ys.map fun v : FinitePrime K => v.asIdeal).prod,?_,?_,?_⟩
  · rw [hI,← he]
    exact (hy.map _).prod_dvd_prod
  · rwa [ideal_list_norm]
  · rwa [ideal_list_norm]

end SelmerRank
