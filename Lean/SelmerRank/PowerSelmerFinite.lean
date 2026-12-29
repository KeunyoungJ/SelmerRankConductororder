import SelmerRank.HeightComparison
import SelmerRank.AxisClasses
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

abbrev EmptyPowerSelmer (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := n)

def emptySelmerRep (n : ℕ) (a : EmptyPowerSelmer K n) : Kˣ :=
  Quotient.out a.val

theorem emptySelmerRep_spec (n : ℕ) (a : EmptyPowerSelmer K n) :
    powerClass n (emptySelmerRep n a) = a.val := Quotient.out_eq a.val

theorem emptySelmerRep_order_dvd (n : ℕ) (a : EmptyPowerSelmer K n) (v : FinitePrime K) :
    (n:ℤ) ∣ ordPrime K v (emptySelmerRep n a) := by
  apply (valuation_mod_eq_one_iff n v _).mp
  rw [emptySelmerRep_spec]
  exact a.property v (Set.notMem_empty v)

def nthRootIdeal (n : ℕ) (d : Kˣ) : NFFractionalIdeal K :=
  ∏ᶠ v : FinitePrime K, (v.asIdeal : NFFractionalIdeal K) ^ (ordPrime K v d / (n:ℤ))

theorem nthRootIdeal_ne_zero (n : ℕ) (d : Kˣ) :
    nthRootIdeal n d ≠ 0 :=
  finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

theorem nthRootIdeal_count (n : ℕ) (d : Kˣ) (v : FinitePrime K) :
    FractionalIdeal.count K v (nthRootIdeal n d) = ordPrime K v d / (n:ℤ) :=
  FractionalIdeal.count_finprod K v _ ((ordPrime_cofinite d).mono (fun v hv => by simp [hv]))

def nthRootIdealUnit (n : ℕ) (d : Kˣ) : (NFFractionalIdeal K)ˣ :=
  Units.mk0 (nthRootIdeal n d) (nthRootIdeal_ne_zero n d)

theorem nthRootIdeal_pow (n : ℕ) {d : Kˣ} (_hn : 0 < n)
    (hd : ∀ v : FinitePrime K, (n:ℤ) ∣ ordPrime K v d) :
    nthRootIdealUnit n d ^ n = toPrincipalIdeal (𝓞 K) K d := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,coe_toPrincipalIdeal]
  change nthRootIdeal n d ^ n = FractionalIdeal.spanSingleton (𝓞 K)⁰ (d:K)
  conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
    (pow_ne_zero n (nthRootIdeal_ne_zero n d))]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr d.ne_zero)]
  apply finprod_congr
  intro v
  rw [FractionalIdeal.count_pow,nthRootIdeal_count,← ordPrime_eq_count,Int.mul_ediv_cancel' (hd v)]

def emptySelmerRootClass (n : ℕ) (a : EmptyPowerSelmer K n) : ClassGroup (𝓞 K) :=
  ClassGroup.mk K (nthRootIdealUnit n (emptySelmerRep n a))

theorem emptySelmer_same_root_class (n : ℕ) (hn : 0 < n) (a b : EmptyPowerSelmer K n)
    (he : emptySelmerRootClass n a = emptySelmerRootClass n b) :
    ∃ z : (𝓞 K)ˣ, a = b * selmerGroup.fromUnit (K := K) (n := n) z := by
  let d := emptySelmerRep n a
  let d' := emptySelmerRep n b
  let I := nthRootIdealUnit n d
  let J := nthRootIdealUnit n d'
  have h : ClassGroup.mk K (J⁻¹*I) = 1 := by
    change ClassGroup.mk K I = ClassGroup.mk K J at he
    rw [map_mul,map_inv,he,inv_mul_cancel]
  obtain ⟨u,hu⟩ := (FractionalIdeal.isPrincipal_iff ((J⁻¹*I : (NFFractionalIdeal K)ˣ) :
    NFFractionalIdeal K)).mp ((ClassGroup.mk_eq_one_iff).mp h)
  have hun : u ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hu
    exact (J⁻¹*I).ne_zero hu
  let z := Units.mk0 u hun
  have hJ : I = J*toPrincipalIdeal (𝓞 K) K z := by
    have hh : J⁻¹*I = toPrincipalIdeal (𝓞 K) K z := by
      apply Units.ext
      rw [coe_toPrincipalIdeal]
      exact hu
    rw [← hh,mul_inv_cancel_left]
  have hI : I^n = toPrincipalIdeal (𝓞 K) K d := nthRootIdeal_pow n hn (emptySelmerRep_order_dvd n a)
  have hJ' : J^n = toPrincipalIdeal (𝓞 K) K d' := nthRootIdeal_pow n hn (emptySelmerRep_order_dvd n b)
  have heq : toPrincipalIdeal (𝓞 K) K d = toPrincipalIdeal (𝓞 K) K (d'*z^n) := by
    rw [← hI,hJ,mul_pow,hJ',map_mul,map_pow]
  have hp : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((d'*z^n : Kˣ):K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (d:K) := by
    simpa only [coe_toPrincipalIdeal] using congrArg Units.val heq.symm
  obtain ⟨r,hr⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hp
  have hrep : d = d'*z^n*Units.map (algebraMap (𝓞 K) K).toMonoidHom r := by
    apply Units.ext
    rw [Units.val_mul,Units.coe_map]
    change (d:K) = ((d'*z^n : Kˣ):K) * algebraMap (𝓞 K) K (r:𝓞 K)
    rw [mul_comm]
    exact hr.symm
  refine ⟨r,?_⟩
  apply Subtype.ext
  change a.val = b.val*powerClass n (Units.map (algebraMap (𝓞 K) K).toMonoidHom r)
  rw [← emptySelmerRep_spec n a,← emptySelmerRep_spec n b]
  change powerClass n d = powerClass n d' * _
  rw [hrep,map_mul,map_mul]
  have hz : powerClass n (z^n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩
  rw [hz]
  exact congrArg (fun q : PowerClasses K n => q * powerClass n (Units.map (algebraMap (𝓞 K) K).toMonoidHom r)) (mul_one (powerClass n d'))

theorem emptySelmer_finite (n : ℕ) (hn : 0 < n) : Finite (EmptyPowerSelmer K n) := by
  let U := selmerGroup.fromUnit (R := 𝓞 K) (K := K) (n := n)
  have : Fact (0 < n) := ⟨hn⟩
  have hker : U.ker = (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := selmerGroup.fromUnit_ker
  have : Finite ((𝓞 K)ˣ ⧸ U.ker) := by
    rw [hker]
    exact Subgroup.finiteIndex_iff_finite_quotient.mp (Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn.ne')
  let : Finite U.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange U).toEquiv
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_finite_fibers (emptySelmerRootClass n) (Set.toFinite _)
  rintro c ⟨b,_,hb⟩
  let S := (Set.univ : Set (EmptyPowerSelmer K n)) ∩ emptySelmerRootClass n ⁻¹' {c}
  let q (a : S) : U.range := by
    refine ⟨b⁻¹*a.val,?_⟩
    have ha : emptySelmerRootClass n a.val = c := a.property.2
    obtain ⟨r,hr⟩ := emptySelmer_same_root_class n hn a.val b (ha.trans hb.symm)
    exact ⟨r,by rw [hr,inv_mul_cancel_left]⟩
  let : Finite S := Finite.of_injective q (fun a a' h => Subtype.ext
    (mul_left_cancel (congrArg Subtype.val h)))
  exact Set.toFinite _

theorem powerSelmerFiniteness_proved : PowerSelmerFiniteness K := by
  intro S n hS hn
  let U := selmerGroup (K := K) (S := S) (n := n)
  let V := selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := n)
  let f := selmerGroup.valuation (K := K) (S := S) (n := n)
  let : NeZero n := ⟨hn.ne'⟩
  let : Finite S := hS.to_subtype
  let : Finite V := emptySelmer_finite n hn
  let : Finite f.ker := by
    rw [show f.ker = V.subgroupOf U from selmerGroup.valuation_ker_eq]
    exact Finite.of_equiv V (Subgroup.subgroupOfEquivOfLe
      (show V ≤ U from selmerGroup.monotone (Set.empty_subset _))).symm.toEquiv
  let : Finite f.range := Finite.of_injective (fun x : f.range => x.val) Subtype.val_injective
  let : Finite (U ⧸ f.ker) := Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
  exact Finite.of_subgroup_quotient f.ker

end SelmerRank
