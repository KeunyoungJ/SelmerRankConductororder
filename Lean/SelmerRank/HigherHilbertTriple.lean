import SelmerRank.HigherHilbertInert
import SelmerRank.HigherFourRay

/-! The splitting alternatives for three quadratic extensions with product one
in the squareclass group. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L


include hσ in
theorem unramified_split_card (v : FinitePrime K) (he : ∀ w : FinitePrime L, underPrime K w = v →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (primesAbove (K:=L) v).card = 2 - (finiteHilbertBit v d (globalUniformizer v)).val := by
  rw [unramified_bit d h σ hσ v he,globalUniformizer_order,Int.cast_one]
  by_cases ht : (primesAbove (K:=L) v).card = 2
  · rw [ite_eq_left ht,ht]
    decide
  rw [ite_eq_right ht]
  obtain ⟨w,rfl⟩ : ∃ w : FinitePrime L, underPrime K w = v := over_exists v
  have hg := not_not.mp ((quadratic_prime_card d h σ hσ w).not.mp ht)
  have hi : primesAbove (K:=L) (underPrime K w) = {w} := by
    ext u
    rw [mem_primesAbove,Finset.mem_singleton]
    exact ⟨fun hu => (quadratic_prime_orbit d h σ hσ w u hu).elim id (fun e => e.trans hg),
      congrArg (underPrime K)⟩
  rw [hi,Finset.card_singleton]
  decide

variable (a b c : Kˣ) (ha : ∀ x : K, x^2 ≠ a.val) (hb : ∀ x : K, x^2 ≠ b.val)
  (hc : ∀ x : K, x^2 ≠ c.val) [NumberField (QuadraticField a ha)] [NumberField (QuadraticField b hb)]
  [NumberField (QuadraticField c hc)]
  (σ₁ : QuadraticField a ha ≃ₐ[K] QuadraticField a ha) (h₁ : σ₁ ≠ 1)
  (σ₂ : QuadraticField b hb ≃ₐ[K] QuadraticField b hb) (h₂ : σ₂ ≠ 1)
  (σ₃ : QuadraticField c hc ≃ₐ[K] QuadraticField c hc) (h₃ : σ₃ ≠ 1)

include h₁ h₂ h₃ in
theorem unramified_triple (he : c = a*b) (S : Finset (FinitePrime K))
    (hu₁ : ∀ w : FinitePrime (QuadraticField a ha), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hu₂ : ∀ w : FinitePrime (QuadraticField b hb), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hu₃ : ∀ w : FinitePrime (QuadraticField c hc), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    QuadraticEuler.SplitTriple (QuadraticField a ha) (QuadraticField b hb) (QuadraticField c hc) S := by
  intro v hv
  dsimp only
  rw [unramified_split_card a ha σ₁ h₁ v (fun w hw => hu₁ w (hw.symm ▸ hv)),
      unramified_split_card b hb σ₂ h₂ v (fun w hw => hu₂ w (hw.symm ▸ hv)),
      unramified_split_card c hc σ₃ h₃ v (fun w hw => hu₃ w (hw.symm ▸ hv)),
      he,hilbert_finite_symm v (a*b),hilbert_finite_mul,
      hilbert_finite_symm v (globalUniformizer v) a,hilbert_finite_symm v (globalUniformizer v) b]
  generalize finiteHilbertBit v a (globalUniformizer v) = u
  generalize finiteHilbertBit v b (globalUniformizer v) = t
  revert u t
  decide

end SelmerRank.HigherRecord

