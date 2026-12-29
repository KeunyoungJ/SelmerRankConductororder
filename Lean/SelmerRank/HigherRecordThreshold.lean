import SelmerRank.HigherRecordNorm

/-! All content classes use one dyadic threshold. The exceptional primes
already contain the support of both fixed discriminant multipliers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

theorem wild_factor (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S)
    (v : FinitePrime K) (hv : v ∉ S) :
    coeffOrder v (24^12:K) = 0 ∧ coeffOrder v (6^12:K) = 0 := by
  obtain ⟨h2,h3⟩ := coeffOrder_two_three v (fun h => hv (hS ((mem_wildPlaces v).mpr h)))
  constructor
  · rw [show (24:K) = 2^3*3 by norm_num,coeffOrder_pow v (by norm_num),
      coeffOrder_mul v (by norm_num) (by norm_num),coeffOrder_pow v (by norm_num),h2,h3]
    norm_num
  · rw [show (6:K) = 2*3 by norm_num,coeffOrder_pow v (by norm_num),
      coeffOrder_mul v (by norm_num) (by norm_num),h2,h3]
    norm_num

theorem common_threshold {I : Type} [Fintype I] [Nonempty I] (P : I → ℝ → Prop)
    (h : ∀ i, ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, P i Z) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ i Z, Z₀ ≤ Z → P i Z := by
  choose Y hY ht using h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ Y Finset.univ_nonempty
  exact ⟨Y i,hY i,fun j Z hz => ht j Z ((hi j (Finset.mem_univ _)).trans hz)⟩

theorem retained_threshold {n e : ℕ} (D : HomogeneousDiscriminant n e)
    (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ) (hb : 0 < b)
    (k : K) (hk : k ≠ 0) (hs : ∀ c v, v ∉ T c → coeffOrder v k = 0) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ c X Z, Z₀ ≤ Z →
      ∀ i : Retained hC m U c (T c) b X Z, ∀ x : AdelicVectors K (n+1),
      (∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) =
        algebraMap K (LocalField v) (k * (shortCurve i.1.val).Δ)) →
      ∀ f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
        f x (D.activePrimes (T c) x) ≤ upper D (T c) (Z^b) f x := by
  have h (c) := retained_upper D (T c) hC m U c b hb k hk (hs c)
  choose Y hY ht using h
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ Y Finset.univ_nonempty
  exact ⟨Y c,hY c,fun j X Z hz => ht j X Z ((hc j (Finset.mem_univ _)).trans hz)⟩

end SelmerRank.HigherRecord
