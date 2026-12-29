import SelmerRank.HigherRayGenerator
import SelmerRank.HigherQuadraticSeries

/-! An arbitrary finite modulus and the signed ray quotient index bound. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry CubicRayClass CubicIdealSeries CubicDivisor Filter
variable {K : Type} [Field K] [NumberField K]

variable (R : Finset (FinitePrime K))

variable (n : R → ℕ)

def rayModulus : IntegralContent K :=
  ⟨∏ v ∈ R.attach, v.val.asIdeal ^ n v, mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.val.ne_bot)⟩

theorem ray_modulus_le (v : R) :
    (rayModulus R n).val ≤ v.val.asIdeal ^ n v :=
  Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ (Finset.mem_attach R v))

theorem ray_modulus_coprime (hn : ∀ v, 0 < n v) (I : IntegralContent K) :
    Away R I ↔ IsCoprime I.val (rayModulus R n).val := by
  constructor
  · intro h
    apply IsCoprime.prod_right
    intro v _
    have hc : IsCoprime I.val v.val.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq,eq_top_iff]
      by_contra hn'
      obtain ⟨P,hP,h'⟩ := Ideal.exists_le_maximal _ (fun he => hn' (le_of_eq he.symm))
      have e := (v.val.isPrime.isMaximal v.val.ne_bot).eq_of_le hP.ne_top (le_sup_right.trans h')
      exact h v.val v.property (Ideal.dvd_iff_le.mpr (le_sup_left.trans (h'.trans (le_of_eq e.symm))))
    exact hc.pow_right
  · intro h v hv hd
    have hb := (ray_modulus_le R n ⟨v,hv⟩).trans
      (Ideal.dvd_iff_le.mp (dvd_pow_self _ (hn ⟨v,hv⟩).ne'))
    rw [Ideal.isCoprime_iff_sup_eq] at h
    exact v.isPrime.ne_top (top_unique (h ▸ sup_le (Ideal.dvd_iff_le.mp hd) hb))

theorem signed_index_bound {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hBW : BarroeroWidmerInput) (hd : Module.finrank K L = 2)
    (hn : ∀ v, 0 < n v)
    {G : Type} [CommGroup G] [Fintype G] (g : SignedRay R (rayModulus R n) →* G)
    (hg : Function.Surjective g) (h₂ : ∀ x : G, x^2 = 1)
    (hs : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 →
      g (signedLabel R (rayModulus R n) (prime v)) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Fintype.card G ≤ 2 := by
  apply QuadraticEuler.ideal_index_bound_of_asymptotic hd R (g ∘ signedLabel R (rayModulus R n))
    _ _ h₂ hs he
  · exact signed_asymptotic R _ hBW (ray_modulus_coprime R n hn) _ hg
  · rw [Function.comp_apply,signed_label_one,map_one]
  · intro v hv I hI
    have hp : Away R (prime v) := by
      simpa using (away_prime_mul hv 1).mpr (away_one R)
    simp only [Function.comp_apply]
    rw [signed_label_mul R _ _ _ hp hI,map_mul]

end SelmerRank.HigherRecord

