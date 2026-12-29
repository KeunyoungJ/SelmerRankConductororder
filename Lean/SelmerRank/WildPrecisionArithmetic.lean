import SelmerRank.LocalSquareNeighborhood

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Freitas--Siksek Lemma 4.3 and the potential-multiplicative criterion:
when the j-invariant has negative order the exponent is determined by
the quadratic extension defined by -c6/c4. -/
def PotentiallyMultiplicativeInput (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (W V : WeierstrassCurve (LocalField v)),
    W.Δ ≠ 0 → V.Δ ≠ 0 →
    1 < localValuation v (W.c₄^3/W.Δ) →
    1 < localValuation v (V.c₄^3/V.Δ) →
    (∃ u : LocalField v, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) →
    localConductorExponent v hC W = localConductorExponent v hC V

theorem primitive_high_form_AB (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (m : ℕ) (hm : wildDepthBound v < m) (hp : localPrimitive v p)
    (hF : localForm v p ∈ localResidueIdeal v m) :
    (p.1 ≠ 0 ∧ localNatOrder v p.1 ≤ wildDepthBound v) ∧
      (p.2 ≠ 0 ∧ localNatOrder v p.2 ≤ wildDepthBound v) := by
  have hB := primitive_high_form_B v p m hm hp hF
  let x := (4:LocalField v)*(p.1:LocalField v)^3
  let y := (27:LocalField v)*(p.2:LocalField v)^2
  let val := localValuation v
  have hs : val (y+x) ≤ residueThreshold m := by rw [add_comm]; exact hF
  have h4 := localNatOrder_val v (4:LocalIntegers v) (localNatCast_ne_zero v (by decide : (4:ℕ) ≠ 0))
  have h27 := localNatOrder_val v (27:LocalIntegers v) (localNatCast_ne_zero v (by decide : (27:ℕ) ≠ 0))
  have hy : val y = residueThreshold (localNatOrder v 27+2*localNatOrder v p.2) := by
    dsimp [y,val]
    rw [map_mul,map_pow,show localValuation v (27:LocalField v) = _ from h27,
      localNatOrder_val v _ hB.1,residueThreshold_pow,residueThreshold_mul]
  have hvalB : residueThreshold (wildDepthBound v) ≤ val y := by
    rcases hp with hA|hB'
    · rw [localResidueIdeal_iff,not_or,not_le] at hA
      have hX : residueThreshold (wildDepthBound v) ≤ val x := by
        dsimp [x,val]
        rw [map_mul,map_pow,show localValuation v (4:LocalField v) = _ from h4,
          localNatOrder_val v _ hA.1,residueThreshold_pow,residueThreshold_mul]
        apply residueThreshold_antitone
        unfold wildDepthBound
        omega
      have hlt : residueThreshold m < residueThreshold (wildDepthBound v) := by
        rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
        omega
      rw [add_comm] at hs
      rw [valuation_cancel_terms v x y hs (hlt.trans_le hX)]
      exact hX
    · rw [localResidueIdeal_iff,not_or,not_le] at hB'
      rw [hy]
      apply residueThreshold_antitone
      unfold wildDepthBound
      omega
  have hlt : residueThreshold m < residueThreshold (wildDepthBound v) := by
    rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
    omega
  have he := valuation_cancel_terms v y x hs (hlt.trans_le hvalB)
  have ha : p.1 ≠ 0 := by
    intro hh
    have hz : val x = 0 := by dsimp [x,val]; rw [hh]; simp
    exact WithZero.exp_ne_zero (hy.symm.trans (he.symm.trans hz))
  have hX : residueThreshold (wildDepthBound v) ≤ val x := he ▸ hvalB
  dsimp [x,val] at hX
  rw [map_mul,map_pow,show localValuation v (4:LocalField v) = _ from h4,
    localNatOrder_val v _ ha,residueThreshold_pow,residueThreshold_mul,
    residueThreshold,residueThreshold,WithZero.exp_le_exp] at hX
  exact ⟨⟨ha,by omega⟩,hB⟩

def highDiscThreshold (v : FinitePrime K) : ℕ :=
  max (localNatOrder v 16 + wildDepthBound v + 1)
    (3*(localNatOrder v 48+wildDepthBound v)+1)

theorem primitive_high_disc_AB (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hp : localPrimitive v p) (hd : localDiscriminant v p ∈ localResidueIdeal v (highDiscThreshold v)) :
    (p.1 ≠ 0 ∧ localNatOrder v p.1 ≤ wildDepthBound v) ∧
      (p.2 ≠ 0 ∧ localNatOrder v p.2 ≤ wildDepthBound v) := by
  apply primitive_high_form_AB v p (highDiscThreshold v-localNatOrder v 16)
  · unfold highDiscThreshold
    omega
  · exact hp
  · exact localDiscriminant_depth v p _ hd

theorem primitive_high_disc_j (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hp : localPrimitive v p) (hd : localDiscriminant v p ∈ localResidueIdeal v (highDiscThreshold v))
    (hn : localForm v p ≠ 0) :
    1 < localValuation v ((localEquation v p).c₄^3/(localEquation v p).Δ) := by
  have ha := (primitive_high_disc_AB v p hp hd).1
  have h48 := localNatOrder_val v (48:LocalIntegers v) (localNatCast_ne_zero v (by decide : (48:ℕ) ≠ 0))
  rw [map_div₀,map_pow,localEquation_c4,map_mul,Valuation.map_neg,
    show localValuation v (48:LocalField v) = _ from h48,localNatOrder_val v _ ha.1,
    residueThreshold_mul,residueThreshold_pow,localEquation_disc]
  have hne : localValuation v (localDiscriminant v p:LocalField v) ≠ 0 :=
    (localValuation v).ne_zero_iff.mpr (fun h => localDisc_nonzero v p hn (Subtype.ext h))
  rw [lt_div_iff₀ (zero_lt_iff.mpr hne),one_mul]
  refine (show localValuation v (localDiscriminant v p:LocalField v) ≤ residueThreshold (highDiscThreshold v) from hd).trans_lt ?_
  rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
  unfold highDiscThreshold
  omega

/-- Perturbing a nonzero coefficient of bounded order through sufficiently
deep congruence changes it by a nonzero square multiplier. -/
theorem coefficient_square_stable (v : FinitePrime K) (a b : LocalIntegers v) (L n : ℕ)
    (ha : a ≠ 0) (horder : localNatOrder v a ≤ L) (hn : L+2*localNatOrder v 2+1 ≤ n)
    (hab : b-a ∈ localResidueIdeal v n) :
    ∃ r : LocalField v, r ≠ 0 ∧ (b:LocalField v) = r^2*(a:LocalField v) := by
  have ha' : (a:LocalField v) ≠ 0 := fun h => ha (Subtype.ext h)
  let u := (b:LocalField v)/(a:LocalField v)
  have hu : localValuation v (u-1) ≤ residueThreshold (2*localNatOrder v 2+1) := by
    rw [show u-1 = ((b:LocalField v)-a)/a by dsimp [u]; field_simp]
    rw [map_div₀,localNatOrder_val v a ha,div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),
      residueThreshold_mul]
    exact (show localValuation v ((b:LocalField v)-a) ≤ residueThreshold n from hab).trans
      (residueThreshold_antitone (by omega))
  obtain ⟨r,hr⟩ := square_of_close_one v u hu
  have he := (eq_div_iff ha').mp hr
  refine ⟨r,?_,he.symm⟩
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hr
  have hval : localValuation v (u-1) = 1 := by rw [← hr,zero_sub,Valuation.map_neg,map_one]
  rw [hval,residueThreshold,← WithZero.exp_zero,WithZero.exp_le_exp] at hu
  omega

theorem high_disc_conductor_stable (hC : LocalConductorInput K) (hP : PotentiallyMultiplicativeInput hC)
    (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v) (n : ℕ)
    (hprec : max (highDiscThreshold v) (wildDepthBound v+2*localNatOrder v 2+1) ≤ n)
    (hp : localPrimitive v p) (hq : localPrimitive v q)
    (hnp : localForm v p ≠ 0) (hnq : localForm v q ≠ 0)
    (hd : localDiscriminant v p ∈ localResidueIdeal v (highDiscThreshold v))
    (hc : localPairCongruent v n p q) :
    localConductorExponent v hC (localEquation v p) = localConductorExponent v hC (localEquation v q) := by
  have hd' := (localResidueIdeal_congruent ((le_max_left _ _).trans hprec)
    (localDiscriminant_congruent hc)).mp hd
  have hAB := primitive_high_disc_AB v p hp hd
  obtain ⟨r,hr,ha⟩ := coefficient_square_stable v p.1 q.1 (wildDepthBound v) n hAB.1.1 hAB.1.2
    ((le_max_right _ _).trans hprec) (localPairCongruent_symm hc).1
  obtain ⟨t,ht,hb⟩ := coefficient_square_stable v p.2 q.2 (wildDepthBound v) n hAB.2.1 hAB.2.2
    ((le_max_right _ _).trans hprec) (localPairCongruent_symm hc).2
  apply hP v _ _ (localEquation_nonsingular v p hnp) (localEquation_nonsingular v q hnq)
    (primitive_high_disc_j v p hp hd hnp) (primitive_high_disc_j v q hq hd' hnq)
  refine ⟨t/r,div_ne_zero ht hr,?_⟩
  rw [localEquation_c4,localEquation_c6,localEquation_c4,localEquation_c6,ha,hb]
  have h48 : (48:LocalField v) ≠ 0 := fun h => localNatCast_ne_zero v (by decide : (48:ℕ) ≠ 0) (Subtype.ext h)
  have hA : (p.1:LocalField v) ≠ 0 := fun h => hAB.1.1 (Subtype.ext h)
  field_simp [hr,h48,hA]

end SelmerRank
