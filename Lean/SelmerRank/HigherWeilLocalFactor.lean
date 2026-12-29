import SelmerRank.QuarticLocalJacobianFactor
import SelmerRank.RepresentationEulerFactors
import SelmerRank.DiscriminantHeight

/-! Arithmetic calibration at all finite places for a nonzero rational
Jacobian. Mattuck's division formula gives the additional factor 1/|m|.
Its product with the archimedean scalar is one. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open NumberField Filter MeasureTheory
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilLocalFactor

variable {K : Type} [Field K] [NumberField K]

local instance completionCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

def scalar (J : ℚ) (m : ℕ) : ℚ := J / (m:ℚ)

def finite (J : ℚ) (m : ℕ) (v : FinitePrime K) : ℝ :=
  ‖(scalar J m : LocalField v)‖ * representationGoodFactor (primeNorm v) m

theorem scalar_ne {J : ℚ} {m : ℕ} (hJ : J ≠ 0) (hm : m ≠ 0) :
    scalar J m ≠ 0 :=
  div_ne_zero hJ (Nat.cast_ne_zero.mpr hm)

theorem finite_pos {J : ℚ} {m : ℕ} (hJ : J ≠ 0) (hm : m ≠ 0) (v : FinitePrime K) :
    0 < finite J m v :=
  mul_pos (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr (scalar_ne hJ hm)))
    (representationGoodFactor_pos (primeNorm_gt_one v) m)

theorem scalar_local (J : ℚ) (m : ℕ) (hm : m ≠ 0) (v : FinitePrime K) :
    ‖(J:LocalField v)‖ * primeNorm v ^ localNatOrder v m =
      ‖(scalar J m : LocalField v)‖ := by
  have he : ‖(m:LocalField v)‖ = (primeNorm v)^(-(localNatOrder v m:ℤ)) := by
    have ht := localField_norm_integral v m (localNatCast_ne_zero v hm)
    simpa using ht
  rw [scalar,Rat.cast_div,Rat.cast_natCast,norm_div,he,_root_.zpow_neg,zpow_natCast,div_inv_eq_mul]

theorem scalar_finite (K : Type) [Field K] [NumberField K] {a : ℚ} (ha : a ≠ 0) :
    (fun v : FinitePrime K => ‖(a:LocalField v)‖).HasFiniteMulSupport := by
  have h := FinitePlace.hasFiniteMulSupport (show (a:K) ≠ 0 from Rat.cast_ne_zero.mpr ha)
  let e := (FinitePlace.equivHeightOneSpectrum (K:=K)).symm
  have he (v : FinitePrime K) : ‖(a:LocalField v)‖ = e v (a:K) := by
    change _ = FinitePlace.mk v (a:K)
    simp only [FinitePlace.mk_apply,map_ratCast]
  simp_rw [he]
  exact h.preimage e.injective.injOn

theorem scalar_global (K : Type) [Field K] [NumberField K] {a : ℚ} (ha : a ≠ 0) :
    ‖a‖ ^ Module.finrank ℚ K * (∏' v : FinitePrime K, ‖(a:LocalField v)‖) = 1 := by
  have hp := NumberField.prod_abs_eq_one (show (a:K) ≠ 0 from Rat.cast_ne_zero.mpr ha)
  rw [←finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K:=K)).symm] at hp
  change (∏ v : InfinitePlace K, v (a:K)^v.mult) *
    (∏ᶠ v : FinitePrime K, FinitePlace.mk v (a:K)) = 1 at hp
  have hfin (v : FinitePrime K) : ‖(a:LocalField v)‖ = FinitePlace.mk v (a:K) := by
    simp only [FinitePlace.mk_apply,map_ratCast]
  simp_rw [InfinitePlace.map_ratCast,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,←hfin] at hp
  rw [tprod_eq_finprod (scalar_finite K ha)]
  exact hp

theorem finite_good {J : ℚ} {m : ℕ} (hJ : J ≠ 0) (hm : m ≠ 0) :
    ∀ᶠ v : FinitePrime K in cofinite, finite J m v = representationGoodFactor (primeNorm v) m := by
  have hs : ∀ᶠ v : FinitePrime K in cofinite, ‖(scalar J m:LocalField v)‖ = 1 :=
    eventually_cofinite.mpr (scalar_finite K (scalar_ne hJ hm))
  filter_upwards [hs] with v hv
  rw [finite,hv,one_mul]

theorem product (K : Type) [Field K] [NumberField K] {J : ℚ} {m : ℕ}
    (hJ : J ≠ 0) (hm : m ≠ 0) :
    ‖scalar J m‖ ^ Module.finrank ℚ K * (∏' v : FinitePrime K, finite J m v) =
      ∏' v : FinitePrime K, representationGoodFactor (primeNorm v) m := by
  have hf : Multipliable (fun v : FinitePrime K => ‖(scalar J m:LocalField v)‖) :=
    multipliable_of_hasFiniteMulSupport (scalar_finite K (scalar_ne hJ hm))
  have hg := (representationGoodFactor_product (K:=K) m).1.multipliable
  simp_rw [finite]
  rw [hf.tprod_mul hg,←mul_assoc,scalar_global K (scalar_ne hJ hm),one_mul]

section Division

variable (v : FinitePrime K) (E : WeierstrassCurve (LocalField v)) [E.IsElliptic]

abbrev Torsion (m : ℕ) := {P : E.toAffine.Point // m • P = 0}

theorem division_ratio (hM : MattuckInput K) (m : ℕ) (hm : m ≠ 0) :
    (Nat.card (DivisionQuotient E.toAffine.Point m) : ℝ) / Nat.card (Torsion v E m) =
      primeNorm v ^ localNatOrder v m := by
  obtain ⟨hf,hc⟩ := mattuck_division_card v hM E m hm
  have ht : Nat.card (Torsion v E m) ≠ 0 := left_ne_zero_of_mul (hc.symm.trans_ne Nat.card_pos.ne')
  rw [hc,Nat.cast_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht)]
  rfl

theorem division_factor (J : ℚ) (hM : MattuckInput K) (m : ℕ) (hm : m ≠ 0) :
    ‖(J:LocalField v)‖ * representationGoodFactor (primeNorm v) m *
      ((Nat.card (DivisionQuotient E.toAffine.Point m) : ℝ) / Nat.card (Torsion v E m)) =
        finite J m v := by
  rw [division_ratio v E hM m hm,mul_right_comm,scalar_local J m hm,finite]

theorem orbit_factor {O : Type} (J : ℚ) (hM : MattuckInput K) (m : ℕ) (hm : m ≠ 0)
    (s : O → ℕ) (hO : Nat.card O = Nat.card (DivisionQuotient E.toAffine.Point m))
    (hs : ∀ o, s o = Nat.card (Torsion v E m)) :
    ENNReal.ofReal ‖(J:LocalField v)‖ *
        ENNReal.ofReal (representationGoodFactor (primeNorm v) m) *
        (∑' o : O, (s o:ℝ≥0∞)⁻¹) = ENNReal.ofReal (finite J m v) := by
  obtain ⟨hf,hc⟩ := mattuck_division_card v hM E m hm
  have ht : Nat.card (Torsion v E m) ≠ 0 := left_ne_zero_of_mul (hc.symm.trans_ne Nat.card_pos.ne')
  have hn : Nat.card O ≠ 0 := hO.trans_ne Nat.card_pos.ne'
  let : Finite O := Nat.finite_of_card_ne_zero hn
  let : Fintype O := Fintype.ofFinite _
  have hp : 0 ≤ representationGoodFactor (primeNorm v) m :=
    (representationGoodFactor_pos (primeNorm_gt_one v) m).le
  simp_rw [hs]
  rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,hO,
    ← division_factor v E J hM m hm,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hp),
    ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,div_eq_mul_inv]

end Division

end SelmerRank.HigherWeilLocalFactor
