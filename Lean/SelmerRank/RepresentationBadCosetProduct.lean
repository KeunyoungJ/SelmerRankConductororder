import SelmerRank.QuadricLocalCartan
import SelmerRank.PfaffianLocalCartan
import SelmerRank.InvariantPairIdealFactor
import SelmerRank.PfaffianLocalSeries
import SelmerRank.LocalQuotientDensity

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Filter
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem localNatOrder_globalInteger (v : FinitePrime K) (a : 𝓞 K) (ha : a≠0) :
    localNatOrder v (algebraMap (𝓞 K) (LocalIntegers v) a)=
      (coeffOrder v (algebraMap (𝓞 K) K a)).toNat := by
  have h : algebraMap (𝓞 K) K a≠0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr ha
  have he : (algebraMap (𝓞 K) (LocalIntegers v) a:LocalField v)=algebraMap K (LocalField v) (algebraMap (𝓞 K) K a) := rfl
  have hne : algebraMap (𝓞 K) (LocalIntegers v) a≠0 := by
    intro hz
    rw [hz,ZeroMemClass.coe_zero] at he
    exact ((map_ne_zero _).mpr h) he.symm
  have hr := completionOrder_localNatOrder v _ hne
  rw [he,completionOrder_algebraMap v h] at hr
  omega

theorem localNatOrder_mul_of_ne_zero (v : FinitePrime K) (a b : LocalIntegers v) (ha : a≠0) (hb : b≠0) :
    localNatOrder v (a*b)=localNatOrder v a+localNatOrder v b := by
  apply residueThreshold_injective
  rw [← residueThreshold_mul,← localNatOrder_val v _ (mul_ne_zero ha hb),
    ← localNatOrder_val v _ ha,← localNatOrder_val v _ hb]
  exact map_mul (localValuation v) (a:LocalField v) (b:LocalField v)

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

theorem badOrder_eq_localNatOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (v : FinitePrime K) (hv : v∈idealPrimeSupport (D.badIdeal x)) :
    D.badOrder x v=localNatOrder v (D.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))) := by
  have hp := (mem_idealPrimeSupport (D.badIdeal x) v).mp hv
  rw [D.badIdeal_multiplicity] at hp
  have hs := D.badOrder_pos x v (Nat.pos_of_ne_zero hp)
  change (if v∈D.exceptionalPlaces K ∨ D.singular (fun i=>residueMap v (x i)) then _ else 0)=_
  rw [ite_eq_left hs]
  change (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat=localNatOrder v (MvPolynomial.eval
    (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)) (D.poly (LocalIntegers v)))
  rw [← D.eval_map]
  exact (localNatOrder_globalInteger v (D.eval x) hx).symm

end HomogeneousDiscriminant

/-- The actual finite bad-prime coset product. The bound on local
cardinality may vary with the representation; every valuation in
the bad ideal is retained in the norm. -/
theorem badIdeal_localCosets_product {n e C : ℕ} (D : HomogeneousDiscriminant n e)
    (x : Fin (n+1)→𝓞 K) (A : FinitePrime K→Type)
    (hA : ∀ v∈idealPrimeSupport (D.badIdeal x),Finite (A v) ∧
      Nat.card (A v)≤v.asIdeal.absNorm^(C*D.badOrder x v)) :
    Finite (∀ v : idealPrimeSupport (D.badIdeal x),A v.val) ∧
      (Nat.card (∀ v : idealPrimeSupport (D.badIdeal x),A v.val):ℝ)≤
        ((D.badIdeal x).val.absNorm:ℝ)^C := by
  let S := idealPrimeSupport (D.badIdeal x)
  let (v : S) : Finite (A v.val) := (hA v.val v.property).1
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_pi,Nat.cast_prod,idealNorm_prod]
  calc
    _ ≤ ∏ v : S,(v.val.asIdeal.absNorm:ℝ)^(C*D.badOrder x v.val) := by
      apply Finset.prod_le_prod₀ (fun _ _=>by positivity)
      intro v _
      exact_mod_cast (hA v.val v.property).2
    _ = (∏ v ∈ S,primeNorm v^(idealPrimeMultiplicity (D.badIdeal x) v))^C := by
      simp_rw [D.badIdeal_multiplicity]
      rw [← Finset.prod_attach S (fun v=>primeNorm v^(D.badOrder x v)),← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro v _
      change primeNorm v.val^(C*D.badOrder x v.val)=(primeNorm v.val^(D.badOrder x v.val))^C
      rw [← pow_mul,Nat.mul_comm]

end SelmerRank
