import SelmerRank.HigherRecordLocal
import SelmerRank.QuarticNormalizedCongruence

/-! The depth of the scaled invariant coefficients detects exactly
the prescribed content at a finite place. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem scaled_depth (u : LocalIntegers v) (a : K) (ha : a ≠ 0)
    (n k j : ℕ) (hn : n ≠ 0)
    (he : (u:LocalField v) = (n:LocalField v)^k * algebraMap K (LocalField v) a) :
    u ∈ localResidueIdeal v (k*(localNatOrder v (n:LocalIntegers v)+j)) ↔
      (k:ℤ)*j ≤ coeffOrder v a := by
  rw [mem_localResidueIdeal,he,map_mul,map_pow,localNatOrder_natCast_val v n hn,
    localValuation_algebraMap_exp v ha,residueThreshold_pow (localNatOrder v (n:LocalIntegers v)) k,
    residueThreshold,residueThreshold,
    ←WithZero.exp_add,WithZero.exp_le_exp]
  push_cast
  simp only [mul_add,neg_add]
  omega

theorem pair_depth {d e : ℕ} {D : HomogeneousDiscriminant d e} (I : IntegralInvariantDiscriminant D)
    (x : Fin (d+1) → LocalIntegers v) (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (m : ℕ)
    (hA : ((I.evalA x : LocalIntegers v):LocalField v) = (n:LocalField v)^4 * algebraMap K (LocalField v) p.val.1)
    (hB : ((I.evalB x : LocalIntegers v):LocalField v) = (n:LocalField v)^6 * algebraMap K (LocalField v) p.val.2) :
    content I v (localNatOrder v (n:LocalIntegers v)+m) x ↔ contentOrder v p = m := by
  unfold content IntegralInvariantDiscriminant.localVectorDepth
  rw [scaled_depth v _ _ ha n 4 m hn hA,scaled_depth v _ _ hb n 6 m hn hB,
    add_assoc,scaled_depth v _ _ ha n 4 (m+1) hn hA,scaled_depth v _ _ hb n 6 (m+1) hn hB,
    contentOrder_regular v p ha hb]
  push_cast
  omega


theorem content_of_pair {d e : ℕ} {D : HomogeneousDiscriminant d e} (I : IntegralInvariantDiscriminant D)
    (x : Fin (d+1) → LocalIntegers v) (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (c : IntegralContent K) (hc : contentIdeal p = (c.val : NFFractionalIdeal K))
    (n : ℕ) (hn : n ≠ 0)
    (hA : I.evalA ((LocalIntegers v).subtype ∘ x) / (n:LocalField v)^4 =
      algebraMap K (LocalField v) p.val.1)
    (hB : I.evalB ((LocalIntegers v).subtype ∘ x) / (n:LocalField v)^6 =
      algebraMap K (LocalField v) p.val.2) :
    content I v (localNatOrder v (n:LocalIntegers v)+(contentAt c v).toNat) x := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hn' : (n:LocalField v) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ha' := (div_eq_iff (pow_ne_zero _ hn')).mp hA
  have hb' := (div_eq_iff (pow_ne_zero _ hn')).mp hB
  rw [mul_comm] at ha' hb'
  have h₁ : ((I.evalA x : LocalIntegers v):LocalField v) =
      (n:LocalField v)^4 * algebraMap K (LocalField v) p.val.1 :=
    (I.evalA_map (LocalIntegers v).subtype x).trans ha'
  have h₂ : ((I.evalB x : LocalIntegers v):LocalField v) =
      (n:LocalField v)^6 * algebraMap K (LocalField v) p.val.2 :=
    (I.evalB_map (LocalIntegers v).subtype x).trans hb'
  apply (pair_depth v I x p ha hb n hn _ h₁ h₂).mpr
  rw [←contentIdeal_count,hc,←contentAt,Int.toNat_of_nonneg (contentAt_nonneg c v)]

end SelmerRank.HigherRecord
