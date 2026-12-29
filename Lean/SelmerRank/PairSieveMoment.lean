import SelmerRank.ActualMean
import SelmerRank.ConductorDiscriminant

/-! A moment for the short-pair sieve. If the prescribed content ideal
is a and the actual content is a*c, write b = N(c). Before imposing
primitivity the height in the lattice is b^12 H₀. The product of the
norms selected by the local expansion is at most b D. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem pairSieveTerm_le (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (E : IsoClass K) (hr : regularClass E = true) {s b Z : ℝ}
    (hs : 1 < s) (hb : 1 ≤ b) (hZ : b^12 * correctedHeight E ≤ Z) :
    (b * ((conductorQuotientIdeal hC E).absNorm : ℝ))^s ≤
      ((496:ℝ)^Module.finrank ℚ K)^s * Z^(s-1/6) / b^9 *
        heightMoment ((actualConductorData hC).family negative) correctedHeight s E := by
  let A := (496:ℝ)^Module.finrank ℚ K
  let H := correctedHeight E
  let N := ((actualConductorData hC).candidateNorm E:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 < H := zero_lt_one.trans_le (correctedHeight_one_le E)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (actualConductorData hC).candidateNorm_pos E
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have ht : 0 ≤ s-1/6 := by linarith
  have hz : 0 < Z := (mul_pos (pow_pos hb' 12) hH).trans_le hZ
  have hpow : b^s * b^9 ≤ (b^12)^(s-1/6) := by
    rw [← Real.rpow_natCast_mul hb'.le,← Real.rpow_natCast b 9,← Real.rpow_add hb']
    exact Real.rpow_le_rpow_of_exponent_le hb (by push_cast; linarith)
  have hscale : b^s * b^9 * H^s ≤ Z^(s-1/6) * H^(1/6:ℝ) := by
    calc
      _ ≤ (b^12)^(s-1/6) * H^s := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (b^12*H)^(s-1/6) * H^(1/6:ℝ) := by
        rw [Real.mul_rpow (by positivity) hH.le,mul_assoc,← Real.rpow_add hH,sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hZ ht) (by positivity)
  rw [heightMoment,ite_eq_left hr]
  change _ ≤ A^s * Z^(s-1/6) / b^9 * (H^(1/6:ℝ)/N^s)
  apply le_trans (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (conductorQuotient_norm_le hC E) hb'.le) (by linarith : 0 ≤ s))
  change (b * (A * (H/N)))^s ≤ _
  rw [Real.mul_rpow hb'.le (by positivity),Real.mul_rpow hA.le (by positivity),
    Real.div_rpow hH.le hN.le]
  calc
    _ = A^s * (b^s * b^9 * H^s) / (b^9 * N^s) := by field_simp
    _ ≤ A^s * (Z^(s-1/6) * H^(1/6:ℝ)) / (b^9 * N^s) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) (by positivity)
    _ = _ := by ring

/-- Finite sets of regular classes, for each *excess* content norm b.
The constant is independent of the lattice cutoff Z and of b. -/
theorem pairSieveMoment (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b Z : ℝ, 1 ≤ b → 0 < Z → ∀ U : Finset (IsoClass K),
      (∀ E ∈ U, regularClass E = true ∧ b^12 * correctedHeight E ≤ Z) →
      ∑ E ∈ U, (b * ((conductorQuotientIdeal hC E).absNorm : ℝ))^s ≤ C * Z^(s-1/6) / b^9 := by
  let F := (actualConductorData hC).family (fun _ => false)
  let f := heightMoment F correctedHeight s
  have hm : Summable f := actualHeightMoment hA hC (fun _ => false) hs
  have hnn (E : IsoClass K) : 0 ≤ f E :=
    heightMoment_nonneg F correctedHeight (fun E => zero_le_one.trans (correctedHeight_one_le E)) s E
  let A := ((496:ℝ)^Module.finrank ℚ K)^s
  have ha : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * ∑' E, f E,mul_nonneg ha (tsum_nonneg hnn),?_⟩
  intro b Z hb hZ U hu
  have hb' : 0 < b := zero_lt_one.trans_le hb
  calc
    _ ≤ ∑ E ∈ U, (A * Z^(s-1/6) / b^9) * f E :=
      Finset.sum_le_sum fun E hE => pairSieveTerm_le hC (fun _ => false) E
        (hu E hE).1 hs hb (hu E hE).2
    _ = (A * Z^(s-1/6) / b^9) * ∑ E ∈ U, f E := (Finset.mul_sum _ _ _).symm
    _ ≤ (A * Z^(s-1/6) / b^9) * ∑' E, f E :=
      mul_le_mul_of_nonneg_left (hm.sum_le_tsum U (fun E _ => hnn E)) (by positivity)
    _ = _ := by ring

end SelmerRank
