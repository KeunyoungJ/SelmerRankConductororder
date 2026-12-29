import SelmerRank.TameDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localNatCast_ne_zero (v : FinitePrime K) {n : ℕ} (hn : n ≠ 0) :
    (n : LocalIntegers v) ≠ 0 := by
  intro h
  have he := congrArg (fun x : LocalIntegers v => (x:LocalField v)) h
  change (n : LocalField v) = 0 at he
  apply hn
  apply Nat.cast_injective (R := K)
  apply (algebraMap K (LocalField v)).injective
  simpa using he

def wildDepthBound (v : FinitePrime K) : ℕ :=
  max (localNatOrder v 4+9) (localNatOrder v 27+10)

def wildDensityLoss (v : FinitePrime K) : ℕ :=
  localNatOrder v 16 + localNatOrder v 27 + localNatOrder v 2 + wildDepthBound v

def localDiscriminant (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    LocalIntegers v := -16 * localForm v p

theorem localDiscriminant_continuous (v : FinitePrime K) :
    Continuous (localDiscriminant v) := by
  unfold localDiscriminant
  exact continuous_const.mul (localForm_continuous v)

def primitiveDiscTail (v : FinitePrime K) (j : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ localDiscriminant v p ∈ localResidueIdeal v j}

theorem primitiveDiscTail_measurable (v : FinitePrime K) (j : ℕ) :
    MeasurableSet (primitiveDiscTail v j) :=
  (localPrimitive_measurable v).inter ((localResidueIdeal_open v j).measurableSet.preimage
    (localDiscriminant_continuous v).measurable)

theorem localDiscriminant_depth (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (j : ℕ) (h : localDiscriminant v p ∈ localResidueIdeal v j) :
    localForm v p ∈ localResidueIdeal v (j-localNatOrder v 16) := by
  by_cases hz : localForm v p = 0
  · exact (localResidueIdeal_iff v _ _).mpr (Or.inl hz)
  · have h16 := localNatOrder_val v (16 : LocalIntegers v) (localNatCast_ne_zero v (by decide : (16:ℕ) ≠ 0))
    have hh : localValuation v ((localDiscriminant v p : LocalIntegers v):LocalField v) ≤ residueThreshold j := h
    change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) ≤ _ at hh
    rw [map_mul,Valuation.map_neg,show localValuation v (16:LocalField v) = residueThreshold (localNatOrder v 16) from h16,
      localNatOrder_val v _ hz,residueThreshold_mul,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hh
    exact (localResidueIdeal_iff v _ _).mpr (Or.inr (by omega))

/-- In the high-discriminant region at an arbitrary finite place, the
primitivity condition bounds the valuation of B. -/
theorem primitive_high_form_B (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (m : ℕ) (hm : wildDepthBound v < m) (hp : localPrimitive v p)
    (hF : localForm v p ∈ localResidueIdeal v m) :
    p.2 ≠ 0 ∧ localNatOrder v p.2 ≤ wildDepthBound v := by
  let x := (4:LocalField v)*(p.1:LocalField v)^3
  let y := (27:LocalField v)*(p.2:LocalField v)^2
  let val := localValuation v
  have hs : val (x+y) ≤ residueThreshold m := hF
  have h4 := localNatOrder_val v (4:LocalIntegers v) (localNatCast_ne_zero v (by decide : (4:ℕ) ≠ 0))
  have h27 := localNatOrder_val v (27:LocalIntegers v) (localNatCast_ne_zero v (by decide : (27:ℕ) ≠ 0))
  have hx (ha : p.1 ≠ 0) : val x = residueThreshold (localNatOrder v 4+3*localNatOrder v p.1) := by
    dsimp [x,val]
    rw [map_mul,map_pow,show localValuation v (4:LocalField v) = _ from h4,
      localNatOrder_val v _ ha,residueThreshold_pow,residueThreshold_mul]
  have hy (hb : p.2 ≠ 0) : val y = residueThreshold (localNatOrder v 27+2*localNatOrder v p.2) := by
    dsimp [y,val]
    rw [map_mul,map_pow,show localValuation v (27:LocalField v) = _ from h27,
      localNatOrder_val v _ hb,residueThreshold_pow,residueThreshold_mul]
  have hb : residueThreshold (wildDepthBound v) ≤ val y := by
    rcases hp with hA|hB
    · rw [localResidueIdeal_iff,not_or,not_le] at hA
      have hX : residueThreshold (wildDepthBound v) ≤ val x := by
        rw [hx hA.1]
        apply residueThreshold_antitone
        unfold wildDepthBound
        omega
      have hlt : residueThreshold m < residueThreshold (wildDepthBound v) := by
        rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
        omega
      rw [valuation_cancel_terms v x y hs (hlt.trans_le hX)]
      exact hX
    · rw [localResidueIdeal_iff,not_or,not_le] at hB
      rw [hy hB.1]
      apply residueThreshold_antitone
      unfold wildDepthBound
      omega
  have hb0 : p.2 ≠ 0 := by
    intro he
    have hz : val y = 0 := by dsimp [y,val]; rw [he]; simp
    exact (not_le_of_gt (zero_lt_iff.mpr (show residueThreshold (wildDepthBound v) ≠ 0 from WithZero.exp_ne_zero))) (hz ▸ hb)
  rw [hy hb0,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hb
  exact ⟨hb0,by omega⟩

/-- The primitive discriminant tail at every finite place is bounded by
a geometric tail with a place-dependent constant. For wild places this
is the density estimate used in H eq:mu. -/
theorem primitiveDiscTail_mass (v : FinitePrime K) (j : ℕ) :
    (localPairHaar v).real (primitiveDiscTail v j) ≤
      2 * primeNorm v^(wildDensityLoss v) / primeNorm v^j := by
  by_cases hj : wildDensityLoss v ≤ j
  · by_cases hm : wildDepthBound v < j-localNatOrder v 16
    · let m := j-localNatOrder v 16
      let t := localNatOrder v 27
      let h := localNatOrder v 2 + wildDepthBound v
      have h27 := localNatOrder_val v (27 : LocalIntegers v)
        (localNatCast_ne_zero v (by decide : (27:ℕ) ≠ 0))
      have h2 := localNatOrder_val v (2 : LocalIntegers v)
        (localNatCast_ne_zero v (by decide : (2:ℕ) ≠ 0))
      have hmass := localVerticalMass_le v (primitiveDiscTail_measurable v j) MeasurableSet.univ
        (2 / primeNorm v^(m-(t+h))) (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
        (fun _ _ => Set.mem_univ _) (by
          intro a _
          apply quadraticFiber_mass_le v m t h (4*a^3) 27 h27
          intro b hb
          have hF := localDiscriminant_depth v (a,b) j hb.2
          have hB := primitive_high_form_B v (a,b) m hm hb.1 hF
          change b ≠ 0 ∧ localNatOrder v b ≤ wildDepthBound v at hB
          refine ⟨?_,hF⟩
          rw [map_mul,show localValuation v (2:LocalField v) = _ from h2,
            localNatOrder_val v b hB.1,residueThreshold_mul]
          apply residueThreshold_antitone
          exact Nat.add_le_add_left hB.2 _)
      rw [probReal_univ,one_mul] at hmass
      have he : m-(t+h) + wildDensityLoss v = j := by
        dsimp [m,t,h,wildDensityLoss] at *
        omega
      refine hmass.trans_eq ?_
      rw [← he,pow_add]
      field_simp [(primeNorm_pos v).ne']
    · have hj' : j ≤ wildDensityLoss v := by unfold wildDensityLoss; omega
      have hle : (localPairHaar v).real (primitiveDiscTail v j) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      refine hle.trans ?_
      apply (le_div_iff₀ (pow_pos (primeNorm_pos v) _)).mpr
      rw [one_mul]
      exact (pow_le_pow_right₀ (primeNorm_one_le v) hj').trans
        (le_mul_of_one_le_left (pow_nonneg (primeNorm_pos v).le _) (by norm_num))
  · have hle : (localPairHaar v).real (primitiveDiscTail v j) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    refine hle.trans ?_
    apply (le_div_iff₀ (pow_pos (primeNorm_pos v) _)).mpr
    rw [one_mul]
    exact (pow_le_pow_right₀ (primeNorm_one_le v) (by omega)).trans
      (le_mul_of_one_le_left (pow_nonneg (primeNorm_pos v).le _) (by norm_num))

end SelmerRank
