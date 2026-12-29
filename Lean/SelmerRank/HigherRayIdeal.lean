import SelmerRank.HigherRayLift

/-! Fractional ideals supported away from a finite set of primes. -/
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

variable (R : Finset (FinitePrime K)) (B : IntegralContent K)

def rayIdeals : Subgroup (NFFractionalIdeal K)ˣ where
  carrier := {x | ∀ v ∈ R, FractionalIdeal.count K v x.val = 0}
  one_mem' := fun v _ => FractionalIdeal.count_one K v
  mul_mem' := by
    intro x y hx hy v hv
    rw [Units.val_mul,FractionalIdeal.count_mul _ _ x.ne_zero y.ne_zero,hx v hv,hy v hv,add_zero]
  inv_mem' := by
    intro x hx v hv
    rw [Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,hx v hv,neg_zero]

theorem ray_ideal_mem (I : IntegralContent K) :
    ideal I ∈ rayIdeals R ↔ Away R I :=
  forall_congr' fun v => forall_congr' fun _ => count_zero_iff I v

theorem ray_clear (x : rayIdeals R) :
    ∃ J : IntegralContent K, Away R J ∧ ∀ v : FinitePrime K,
      0 ≤ FractionalIdeal.count K v (ideal J * x.val).val := by
  let f := fun v : FinitePrime K => (-FractionalIdeal.count K v x.val.val).toNat
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    filter_upwards [FractionalIdeal.finite_factors x.val.val] with v hv
    simp [f,hv]
  let J : IntegralContent K := ⟨idealOfOrders f,mem_nonZeroDivisors_of_ne_zero (idealOfOrders_nonzero f hf)⟩
  have hc (v : FinitePrime K) : FractionalIdeal.count K v (ideal J).val = f v :=
    idealOfOrders_count f hf v
  refine ⟨J,fun v hv => (count_zero_iff J v).mp (by rw [hc]; simp [f,x.property v hv]),fun v => ?_⟩
  rw [Units.val_mul,FractionalIdeal.count_mul _ _ (ideal J).ne_zero x.val.ne_zero,hc]
  unfold f
  omega

theorem ray_clear_positive (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val)
    (x : rayIdeals R) :
    ∃ (a : 𝓞 K) (I : IntegralContent K), a ≠ 0 ∧ Ideal.Quotient.mk B.val a = 1 ∧
      (∀ v, 0 < (embed a).1 v) ∧ Away R I ∧
      ideal I = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) * x.val.val := by
  obtain ⟨J,hJ,hc⟩ := ray_clear R x
  obtain ⟨a,ha,hq,h₀,hp⟩ := ray_positive_lift ((hB J).mp hJ)
  let z := Units.mk0 (algebraMap (𝓞 K) K a)
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr h₀)
  have he : (singleton K z).val = (Ideal.span {a} : NFFractionalIdeal K) :=
    (FractionalIdeal.coeIdeal_span_singleton _).symm
  have hi : (singleton K z).val ≤ (ideal J).val := by
    rw [he]
    exact FractionalIdeal.coeIdeal_le_coeIdeal K |>.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  obtain ⟨I,hI⟩ := integral_of_nonneg (singleton K z * x.val) (fun v => by
    rw [Units.val_mul,FractionalIdeal.count_mul _ _ (singleton K z).ne_zero x.val.ne_zero]
    have ht := hc v
    rw [Units.val_mul,FractionalIdeal.count_mul _ _ (ideal J).ne_zero x.val.ne_zero] at ht
    exact ht.trans (add_le_add_left
      ((fractionalIdeal_le_iff_counts (singleton K z).ne_zero (ideal J).ne_zero).mp hi v) _))
  refine ⟨a,I,h₀,hq,hp,?_,by rw [hI]; rfl⟩
  apply (ray_ideal_mem R I).mp
  rw [hI]
  refine (rayIdeals R).mul_mem ?_ x.property
  let S : IntegralContent K := ⟨Ideal.span {a},mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp h₀)⟩
  rw [show singleton K z = ideal S from Units.ext he]
  apply (ray_ideal_mem R S).mpr
  apply (hB S).mpr
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
  have h' : a - 1 ∈ B.val := Ideal.Quotient.eq.mp (hq.trans (map_one _).symm)
  exact Submodule.mem_sup.mpr ⟨a,Ideal.subset_span (by simp),-(a-1),B.val.neg_mem h',by ring⟩

end SelmerRank.HigherRecord

