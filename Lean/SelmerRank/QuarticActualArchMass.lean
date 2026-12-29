import SelmerRank.QuarticArchLatticeUnfolding

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem quarticBetaIntegralPoint_placeWeight (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (q : QuarticAdelicClass K) (x : QuarticBetaIntegralPoint q f.val) :
    quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val)=quarticAdelicLocalWeight f.val := by
  obtain ⟨g,hg⟩ := x.property.1
  change g • f.val=x.val at hg
  have he : quarticAdelicNormalizedBeta q • quarticAdelicModel x.val=
      (quarticAdelicNormalizedBeta q*quarticAdelicDiagonal g) • quarticAdelicModel f.val := by
    rw [←hg,quarticAdelicModel_smul,mul_smul]
  rw [he]
  apply quarticAdelicPlaceWeight_arrival p f hs a ha
  rw [←he]
  exact x.property.2

theorem quarticNormalizedOrbitMass_ennreal (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    ENNReal.ofReal (quarticNormalizedOrbitMass f.val)=
      ENNReal.ofReal (quarticAdelicLocalWeight f.val)*
        ∑' o : QuarticNormalizedIntegralOrbits f.val,
          (Nat.card (stabilizer (quarticBetaGroup o.1) o.2.out.val):ℝ≥0∞)⁻¹ := by
  let : Finite (QuarticNormalizedIntegralOrbits f.val) := (quarticNormalizedOrbitMass_eq p f hs hp).1
  let : Fintype (QuarticNormalizedIntegralOrbits f.val) := Fintype.ofFinite _
  have hl : 0≤quarticAdelicLocalWeight f.val := by
    rw [quarticAdelicLocalWeight_eq p f hs hp]
    positivity
  rw [quarticNormalizedOrbitMass,ENNReal.ofReal_mul hl,finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  let T := stabilizer (quarticBetaGroup o.1) o.2.out.val
  let S := stabilizer ((Matrix.ProjGenLinGroup (Fin 2) K)ᵐᵒᵖ) o.2.out.val
  have hns : o.2.out.val.nonsingular :=
    quarticRationalOrbit_nonsingular f.val f.property.2.2 _ o.2.out.property.1
  let : Finite S := (quarticProjectiveStabilizer_bound _ hns).1
  let : Finite T := Finite.of_injective (fun t : T=>(⟨t.val.val,t.property⟩ : S))
    (fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun s : S=>s.val) h)))
  have hpos : 0<(Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos (α:=T)
  change ENNReal.ofReal (1/(Nat.card T:ℝ))=(Nat.card T:ℝ≥0∞)⁻¹
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

/-- The actual ar193 identity, for one soluble rational orbit and all
normalized finite adelic classes. The integrand includes the full
local place weight and the archimedean window count. -/
theorem quarticActualArchMass (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (r : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f.val)
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K)) (W : Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W) :
    (∑' q : QuarticAdelicClass K,∫⁻ g in F q,∑' x : QuarticBetaIntegralPoint q f.val,
        ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val))*
          quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=
      quarticArchHaarMeasure K W/(Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}:ℝ≥0∞) := by
  have hp (v : FinitePrime K) : 0≤contentOrder v p := by
    rw [←contentIdeal_count,ha]
    exact contentAt_nonneg a v
  let α := ENNReal.ofReal (quarticAdelicLocalWeight f.val)
  have hterm (q : QuarticAdelicClass K) :
      (∫⁻ g in F q,∑' x : QuarticBetaIntegralPoint q f.val,
        ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val))*
          quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=
      α*(quarticArchHaarMeasure K W*∑' o : QuarticBetaIntegralOrbit q f.val,
        (Nat.card (stabilizer (quarticBetaGroup q) o.out.val):ℝ≥0∞)⁻¹) := by
    simp_rw [quarticBetaIntegralPoint_placeWeight p f hs a ha,←show ENNReal.ofReal (quarticAdelicLocalWeight f.val)=α from rfl,
      ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [quarticBetaLatticeUnfolding q f.val f.property.2.2 r hr u hu (F q) W (hF q) hW hw]
  calc
    _ = ∑' q : QuarticAdelicClass K,α*(quarticArchHaarMeasure K W*∑' o : QuarticBetaIntegralOrbit q f.val,
        (Nat.card (stabilizer (quarticBetaGroup q) o.out.val):ℝ≥0∞)⁻¹) := tsum_congr hterm
    _ = quarticArchHaarMeasure K W*(α*∑' o : QuarticNormalizedIntegralOrbits f.val,
        (Nat.card (stabilizer (quarticBetaGroup o.1) o.2.out.val):ℝ≥0∞)⁻¹) := by
      rw [ENNReal.tsum_mul_left]
      simp_rw [ENNReal.tsum_mul_left]
      rw [←ENNReal.tsum_sigma (fun q : QuarticAdelicClass K=>fun o : QuarticBetaIntegralOrbit q f.val=>
        (Nat.card (stabilizer (quarticBetaGroup q) o.out.val):ℝ≥0∞)⁻¹)]
      ac_rfl
    _ = quarticArchHaarMeasure K W*ENNReal.ofReal (quarticNormalizedOrbitMass f.val) := by
      rw [quarticNormalizedOrbitMass_ennreal p f hs hp]
    _ = _ := by
      rw [(quarticNormalizedOrbitMass_eq p f hs hp).2]
      let T := {P : (shortCurve p).toAffine.Point // 2 • P=0}
      let : Finite (RationalStab f.val) := (quarticProjectiveStabilizer_bound _ f.property.2.2).1
      let : Finite T := Finite.of_equiv _ (rationalStabEquiv p f)
      let : Nonempty T := ⟨⟨0,by simp⟩⟩
      have hpos : 0<(Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos (α:=T)
      rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div,div_eq_mul_inv]

end SelmerRank.QuarticDescent
