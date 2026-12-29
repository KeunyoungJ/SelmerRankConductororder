import SelmerRank.HigherRayLabel

/-! Residue and sign data distinguish the ray classes above each ordinary ideal class. -/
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

theorem signed_principal_pair (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val)
    (I J : IntegralContent K) (hI : Away R I) (hJ : Away R J) (a b : 𝓞 K)
    (ha : Ideal.span {a} = I.val) (hb : Ideal.span {b} = J.val)
    (he : Ideal.Quotient.mk B.val a = Ideal.Quotient.mk B.val b)
    (hs : raySign (embed a) = raySign (embed b)) :
    signedLabel R B I = signedLabel R B J := by
  have h₂ : Away R (I*I) := fun v hv hd => (v.prime.dvd_or_dvd hd).elim (hI v hv) (hI v hv)
  obtain ⟨c,hc,hq,h₀,hp⟩ := ray_positive_lift ((hB (I*I)).mp h₂)
  rw [Submonoid.coe_mul,← ha,Ideal.span_singleton_mul_span_singleton] at hc
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hc
  have hn := mul_ne_zero_iff.mp h₀
  have ha₀ := (mul_ne_zero_iff.mp hn.1).1
  have hb₀ : b ≠ 0 := fun hz => nonZeroDivisors.ne_zero J.property
    (by rw [←hb,hz,Ideal.span_singleton_eq_bot.mpr rfl]; rfl)
  rw [signed_label_eq R B I hI,signed_label_eq R B J hJ,← div_eq_one,
    ← map_div (QuotientGroup.mk' (rayPrincipal R B)) (rayIntegral R I hI) (rayIntegral R J hJ)]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨a*a*d,b*a*d,⟨h₀,hq,hp⟩,⟨mul_ne_zero (mul_ne_zero hb₀ ha₀) hn.2,?_,fun v => ?_⟩,?_⟩
  · rw [map_mul,map_mul,←he,←map_mul,←map_mul]
    exact hq
  · have h₁ := hp v
    have h₃ : (embed b).1 v ≠ 0 := by
      change (mixedEmbedding K (algebraMap (𝓞 K) K b)).1 v ≠ 0
      rw [mixedEmbedding_apply_isReal]
      exact (map_ne_zero_iff _ (v.val.embedding_of_isReal v.property).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₀)
    change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K (a*a*d))).1 v at h₁
    change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K (b*a*d))).1 v
    simp only [map_mul,Prod.fst_mul,Pi.mul_apply] at h₁ ⊢
    have h' : (embed a).1 v < 0 ↔ (embed b).1 v < 0 := by
      simpa [raySign] using congrFun hs v
    rw [mul_assoc] at h₁ ⊢
    rcases lt_or_gt_of_ne h₃ with h | h
    · exact mul_pos_of_neg_of_neg h (neg_of_mul_pos_right h₁ (h'.mpr h).le)
    · exact mul_pos h (pos_of_mul_pos_right h₁ (not_lt.mp (mt h'.mp h.not_gt)))
  · rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
      ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,ha,hb]
    simp only [FractionalIdeal.coeIdeal_mul]
    change (ideal I).val * (ideal I).val * _ =
      (ideal J).val * (ideal I).val * _ * (ideal I / ideal J).val
    rw [div_eq_mul_inv,Units.val_mul]
    calc
      _ = (ideal J).val * (ideal I).val * _ * ((ideal I).val * ((ideal J)⁻¹).val) := by
        have h' : (ideal J).val * ((ideal J)⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel (ideal J))
        calc
          _ = _ * ((ideal J).val * ((ideal J)⁻¹).val) := by rw [h',mul_one]
          _ = _ := by ac_rfl

end SelmerRank.HigherRecord

