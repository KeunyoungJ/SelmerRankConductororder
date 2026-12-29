import SelmerRank.QuarticActualArchMass

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

def quarticRationalArchWeightedIntegral (a : IntegralContent K) (f : BinaryQuartic K)
    (r : QuarticArchSpace K) (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (W : Set (QuarticArchGroup K)) : ℝ≥0∞ :=
  ∑' q : QuarticAdelicClass K,∫⁻ g in F q,∑' x : QuarticBetaIntegralPoint q f,
    ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val))*
      quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K

theorem quarticRationalArchWeightedIntegral_normalized (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (r : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f.val)
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K)) (W : Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W)
    (hW₀ : quarticArchHaarMeasure K W≠0) (hWtop : quarticArchHaarMeasure K W≠⊤) :
    (quarticArchHaarMeasure K W)⁻¹*quarticRationalArchWeightedIntegral a f.val r F W=
      ENNReal.ofReal (quarticNormalizedOrbitMass f.val) := by
  have hp (v : FinitePrime K) : 0≤contentOrder v p := by
    rw [←contentIdeal_count,ha]
    exact contentAt_nonneg a v
  rw [quarticRationalArchWeightedIntegral,quarticActualArchMass p f hs a ha r hr u hu F W hF hW hw,
    (quarticNormalizedOrbitMass_eq p f hs hp).2,div_eq_mul_inv,←mul_assoc,
    ENNReal.inv_mul_cancel hW₀ hWtop,one_mul]
  let T := {P : (shortCurve p).toAffine.Point // 2 • P=0}
  let : Finite (RationalStab f.val) := (quarticProjectiveStabilizer_bound _ f.property.2.2).1
  let : Finite T := Finite.of_equiv _ (rationalStabEquiv p f)
  let : Nonempty T := ⟨⟨0,by simp⟩⟩
  have hpos : 0<(Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos (α:=T)
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

/-- The actual arithmetic numerator for a fixed invariant pair is the
archimedean average of the weighted integral rational orbit points, over
the same finite-adelic classes. The representatives may be any section
of the prescribed soluble archimedean orbits. -/
theorem arithmeticOrbitCount_arch (p : Pair K) [Finite (SolubleOrbits p)]
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (r : SolubleOrbits p→QuarticArchSpace K) (hr : ∀ o v,(r o v).nonsingular)
    (u : SolubleOrbits p→QuarticArchGroup K)
    (hu : ∀ o,u o • r o=quarticArchEmbedding o.out.val.val)
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K)) (W : Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W)
    (hW₀ : quarticArchHaarMeasure K W≠0) (hWtop : quarticArchHaarMeasure K W≠⊤) :
    ENNReal.ofReal (arithmeticOrbitCount p)=
      (quarticArchHaarMeasure K W)⁻¹*∑' o : SolubleOrbits p,
        quarticRationalArchWeightedIntegral a o.out.val.val (r o) F W := by
  have hp (v : FinitePrime K) : 0≤contentOrder v p := by
    rw [←contentIdeal_count,ha]
    exact contentAt_nonneg a v
  let : Fintype (SolubleOrbits p) := Fintype.ofFinite _
  rw [arithmeticOrbitCount_normalized p hp,finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun o _=>by
      rw [(quarticNormalizedOrbitMass_eq p o.out.val o.out.property.1 hp).2]
      positivity),←ENNReal.tsum_mul_left,tsum_fintype]
  apply Finset.sum_congr rfl
  intro o _
  exact (quarticRationalArchWeightedIntegral_normalized p o.out.val o.out.property.1 a ha
    (r o) (hr o) (u o) (hu o) F W hF hW hw hW₀ hWtop).symm

end SelmerRank.QuarticDescent
