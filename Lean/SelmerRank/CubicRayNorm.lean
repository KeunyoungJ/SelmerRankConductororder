import SelmerRank.CubicRayBridge
import SelmerRank.CubicRayClass

/-! The tame cyclic cubic norm problem with the existing Barroero–Widmer
input. The analytic index bound is applied to the actual fixed quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
noncomputable section
open NumberField
open scoped Classical NumberField nonZeroDivisors
namespace SelmerRank.CubicRayClass
open CubicDivisor CubicNormIndex CubicIdealSeries CubicTameNorm

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hd : Module.finrank K L = 3)
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "R" => baseSet K L
local notation "S" => ramified K L
local notation "t" => action S hd (ramified_three hd) σ

local instance : (diagonal R).range.Normal where
  conj_mem x hx g := by rw [mul_comm g x,mul_assoc,mul_inv_cancel, mul_one]; exact hx

def quotientMap : RayGroup R →* NormQuotient hd σ :=
  QuotientGroup.lift _ (label hd σ) (by
    rintro _ ⟨x,rfl⟩
    exact label_diagonal hd σ x)

include hσ in
theorem quotientMap_surjective (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) : Function.Surjective (quotientMap hd σ) := by
  intro z
  obtain ⟨x,rfl⟩ := label_surjective hd σ hσ ht z
  exact ⟨QuotientGroup.mk' _ x,rfl⟩

include hσ in
theorem prime_is_trivial (v : FinitePrime K) (hv : v ∉ R) (h : (primesAbove (K:=L) v).card = 3) :
    quotientMap hd σ (rayLabel R (prime v)) = 1 := by
  have hp : Away R (prime v) := by
    simpa only [mul_one] using (away_prime_mul hv 1).mpr (away_one R)
  rw [rayLabel_eq R _ hp]
  exact label_split hd σ hσ v hv h _ (ray_prime R v hp) (ray_component R _ hp)

include hσ in
theorem analytic_index (hBW : BarroeroWidmerInput)
    (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    baseNormIndex (D:=divisor S) (diagonal S) t K ≤ 3 := by
  let : Finite (RayGroup R) := rayGroup_finite R
  let : Finite (NormQuotient hd σ) := quotient_finite hd σ hσ ht
  let : Fintype (NormQuotient hd σ) := Fintype.ofFinite _
  rw [← quotient_card hd σ,Nat.card_eq_fintype_card]
  apply ideal_index_bound_of_asymptotic hd R (quotientMap hd σ ∘ rayLabel R)
  · rw [Function.comp_apply,rayLabel_one,map_one]
  · intro v hv I hI
    have hp : Away R (prime v) := by
      simpa only [mul_one] using (away_prime_mul hv 1).mpr (away_one R)
    rw [Function.comp_apply,rayLabel_mul R _ _ hp hI,map_mul]
    rfl
  · exact quotient_cube hd σ
  · exact prime_is_trivial hd σ hσ
  · exact outside_ramification
  · exact CubicRayBridge.classCount_asymptotic hBW R (modulus R) (residues R)
      (residues_stable R) (rayLabel R) (quotientMap hd σ)
      (quotientMap_surjective hd σ hσ ht) (inverse_generator R)

include hd hσ in
theorem tame_global_norm (hBW : BarroeroWidmerInput)
    (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (b : Module.Basis (Fin 3) K L) (a : Kˣ)
    (ha : ∀ v : FinitePrime K, ∃ u, normAt b (algebraMap K (LocalField v)) u =
      algebraMap K (LocalField v) a) :
    ∃ x : Lˣ, Algebra.norm K (x:L) = (a:K) :=
  global_norm_of_bound hd σ hσ ht (analytic_index hd σ hσ hBW ht) b a ha

end SelmerRank.CubicRayClass
