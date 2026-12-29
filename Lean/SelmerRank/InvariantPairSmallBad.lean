import SelmerRank.QuarticBadRecord
import SelmerRank.RepresentationBadIdealSieve
import SelmerRank.UnweightedCentralCount

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Filter
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

theorem vector_discNorm_factor (hC : LocalConductorInput K) (x : Fin (n+1)→𝓞 K)
    (hx : D.eval x≠0) :
    orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) =
      ((I.integralContentOfVector x hx).absNorm:ℝ)^12 *
        ((actualConductorData hC).candidateNorm (pairClass (I.pairOfVector x hx)):ℝ) *
        ((conductorQuotientIdeal hC (pairClass (I.pairOfVector x hx))).absNorm:ℝ) := by
  let p := I.pairOfVector x hx
  let E := pairClass p
  have hc := contentOrder_cofinite p
  have hcn (v : FinitePrime K) : 0≤contentOrder v p := I.pairOfVector_content_nonneg x hx v
  have he : (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) =
      fun v=>contentOrder v p*12+primitiveDisc v E := by
    funext v
    rw [I.pairOfVector_discOrder x hx v]
    dsimp [p,E]
    ring
  have hnorm : ((I.integralContentOfVector x hx).absNorm:ℝ) =
      orderProduct (fun v=>contentOrder v p) := by
    rw [integralContentOfVector,idealOfOrders_norm _ (hc.mono fun v h=>by change (contentOrder v p).toNat=0; simp [h])]
    congr 1
    funext v
    exact Int.toNat_of_nonneg (hcn v)
  rw [he,orderProduct_add _ _ (hc.mono fun v h=>by simp [h]) (primitiveDisc_cofinite E),
    orderProduct_int_mul _ 12 hc,←hnorm,←normalizedDiscIdeal_norm,
    normalizedDiscIdeal_factor hC E,map_mul,Nat.cast_mul]
  change ((I.integralContentOfVector x hx).absNorm:ℝ)^(12:ℤ) *
    (((actualConductorData hC).candidateNorm E:ℝ) * ((conductorQuotientIdeal hC E).absNorm:ℝ)) = _
  rw [zpow_ofNat,mul_assoc]

theorem smallBad_contentNorm (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (L : ℝ)
    (hL : ((D.badIdeal x).val.absNorm:ℝ)≤L) :
    ((I.integralContentOfVector x hx).absNorm:ℝ)^12≤L := by
  have hd := map_dvd (Ideal.absNorm : Ideal (𝓞 K) →*₀ ℕ) (I.integralContentOfVector_pow_dvd_badIdeal x hx)
  rw [map_pow] at hd
  have hp : 0<(D.badIdeal x).val.absNorm :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨_,mem_nonZeroDivisors_of_ne_zero (D.badIdeal x).property⟩
  exact (by exact_mod_cast Nat.le_of_dvd hp hd : ((I.integralContentOfVector x hx).absNorm:ℝ)^12≤
    (D.badIdeal x).val.absNorm).trans hL

theorem squareDiscNorm_le_bad_mul_quotient_sq (hC : LocalConductorInput K)
    (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (h6 : ∀ v : FinitePrime K,v∉D.exceptionalPlaces K→(6:𝓞 K)∉v.asIdeal) :
    ((D.squareDiscIdeal x).absNorm:ℝ)≤((D.badIdeal x).val.absNorm:ℝ)*
      ((conductorQuotientIdeal hC (pairClass (I.pairOfVector x hx))).absNorm:ℝ)^2 := by
  have hd := map_dvd (Ideal.absNorm : Ideal (𝓞 K) →*₀ ℕ) (I.squareDiscIdeal_dvd_bad_mul_quotient_sq hC x hx h6)
  rw [map_mul,map_pow] at hd
  have hp : 0<(D.badIdeal x).val.absNorm :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨_,mem_nonZeroDivisors_of_ne_zero (D.badIdeal x).property⟩
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hp (pow_pos (conductorQuotient_norm_pos hC _) _)) hd

/-- The actual cutoff in the small-bad-ideal part of H, prop:ar189.
Every positive square-discriminant valuation is retained by the
definition in InvariantPairIdealFactor. -/
theorem smallBad_conductor_cutoff (hC : LocalConductorInput K)
    (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (h6 : ∀ v : FinitePrime K,v∉D.exceptionalPlaces K→(6:𝓞 K)∉v.asIdeal)
    (Z a b B : ℝ) (hZ : 1≤Z) (hb : b≤a/2)
    (hdisc : orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x)))≤B*Z)
    (hsmall : ((D.badIdeal x).val.absNorm:ℝ)≤Z^b)
    (hlarge : Z^a<((D.squareDiscIdeal x).absNorm:ℝ)) :
    ((actualConductorData hC).candidateNorm (pairClass (I.pairOfVector x hx)):ℝ) <
      B*Z^(1-a/4) := by
  let E := pairClass (I.pairOfVector x hx)
  let q := ((conductorQuotientIdeal hC E).absNorm:ℝ)
  let c := ((I.integralContentOfVector x hx).absNorm:ℝ)
  let N := ((actualConductorData hC).candidateNorm E:ℝ)
  have hz : 0<Z := by linarith
  have hq : 0<q := by dsimp [q]; exact_mod_cast conductorQuotient_norm_pos hC E
  have hN : 0<N := by dsimp [N]; exact_mod_cast (actualConductorData hC).candidateNorm_pos E
  have hq2 : Z^a < Z^b*q^2 :=
    hlarge.trans_le ((I.squareDiscNorm_le_bad_mul_quotient_sq hC x hx h6).trans
      (mul_le_mul_of_nonneg_right hsmall (by positivity)))
  have hq' : Z^(a/4)<q := by
    by_contra! hn
    have h2 : q^2≤Z^(a/2) := by
      have h := pow_le_pow_left₀ hq.le hn 2
      rw [← Real.rpow_mul_natCast hz.le] at h
      norm_num at h
      rwa [show a/4*2=a/2 by ring] at h
    have h := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hZ hb) h2 (by positivity) (by positivity)
    rw [← Real.rpow_add hz,show a/2+a/2=a by ring] at h
    exact (not_lt_of_ge h) hq2
  have hc : 1≤c := by
    have hn : (I.integralContentOfVector x hx).absNorm≠0 := by
      intro h
      have he := I.vector_discNorm_factor hC x hx
      rw [h,Nat.cast_zero,zero_pow (by decide : (12:ℕ)≠0),zero_mul,zero_mul] at he
      exact (orderProduct_pos _ (coeffOrder_cofinite _)).ne' he
    dsimp [c]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he := I.vector_discNorm_factor hC x hx
  change _ = c^12*N*q at he
  rw [he] at hdisc
  have hle : N*q≤B*Z := by
    refine le_trans ?_ hdisc
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)
  have hh : N*Z^(a/4)<B*Z := (mul_lt_mul_of_pos_left hq' hN).trans_le hle
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hz _)).mpr at hh
  rw [mul_div_assoc,show Z / Z^(a/4)=Z^(1-a/4) by rw [Real.rpow_sub hz,Real.rpow_one]] at hh
  exact hh

end IntegralInvariantDiscriminant
end SelmerRank
