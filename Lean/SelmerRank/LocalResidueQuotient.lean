import SelmerRank.HilbertCharacter
import SelmerRank.ResiduePacking
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def residueThreshold (n : ℕ) : WithZero (Multiplicative ℤ) :=
  WithZero.exp (-(n:ℤ))

def localResidueIdeal (v : FinitePrime K) (n : ℕ) : Ideal (LocalIntegers v) where
  carrier := {x | localValuation v (x : LocalField v) ≤ residueThreshold n}
  zero_mem' := by simp [residueThreshold]
  add_mem' := by
    intro a b ha hb
    exact ((localValuation v).map_add (a:LocalField v) (b:LocalField v)).trans (max_le ha hb)
  smul_mem' := by
    intro c x hx
    change localValuation v ((c:LocalField v)*(x:LocalField v)) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le c.property).trans hx

theorem mem_localResidueIdeal (v : FinitePrime K) (n : ℕ) (x : LocalIntegers v) :
    x ∈ localResidueIdeal v n ↔ localValuation v (x:LocalField v) ≤ residueThreshold n := Iff.rfl

theorem localValuation_uniformizer (v : FinitePrime K) (k : ℤ) :
    localValuation v (algebraMap K (LocalField v) ((globalUniformizer v)^k : Kˣ)) = WithZero.exp (-k) := by
  rw [localValuation_algebraMap_exp v (Units.ne_zero _),coeffOrder_unit,ordPrime_zpow,globalUniformizer_order,mul_one]

theorem localValuation_ball_open (v : FinitePrime K) (n : ℕ) (x : LocalField v) :
    IsOpen {y : LocalField v | localValuation v (y-x) ≤ residueThreshold n} := by
  let z := algebraMap K (LocalField v) ((globalUniformizer v)^(n:ℤ) : Kˣ)
  have hz : localValuation v z = residueThreshold n := localValuation_uniformizer v _
  let val := localValuation v
  have hzn : z ≠ 0 := by
    intro he
    have hh : localValuation v z ≠ 0 := hz ▸ WithZero.exp_ne_zero
    exact hh (he ▸ map_zero _)
  have hz' : val.restrict z ≠ 0 := (val.restrict.ne_zero_iff).mpr hzn
  have ho := Valued.isOpen_closedBall (LocalField v) (r := val.restrict z) hz'
  have he : {y : LocalField v | localValuation v (y-x) ≤ residueThreshold n} =
      (fun y : LocalField v => y-x) ⁻¹' {a | val.restrict a ≤ val.restrict z} := by
    ext y
    change localValuation v (y-x) ≤ residueThreshold n ↔ val.restrict (y-x) ≤ val.restrict z
    rw [Valuation.restrict_le_iff]
    exact by rw [hz]
  rw [he]
  exact ho.preimage (continuous_id.sub continuous_const)

theorem completion_approx (v : FinitePrime K) (n : ℕ) (x : LocalIntegers v) :
    ∃ a : K, v.valuation K a ≤ 1 ∧
      localValuation v (algebraMap K (LocalField v) a - (x:LocalField v)) ≤ residueThreshold n := by
  obtain ⟨a,ha⟩ := (denseRange_algebraMap K v).exists_mem_open
    (localValuation_ball_open v n (x:LocalField v)) ⟨x,by simp [residueThreshold]⟩
  change localValuation v (algebraMap K (LocalField v) a - (x:LocalField v)) ≤ _ at ha
  refine ⟨a,?_,ha⟩
  rw [← localValuation_algebraMap]
  have hh := (localValuation v).map_add (algebraMap K (LocalField v) a - x) (x:LocalField v)
  rw [sub_add_cancel] at hh
  refine hh.trans (max_le (ha.trans ?_) x.property)
  rw [residueThreshold,← WithZero.exp_zero,WithZero.exp_le_exp]
  omega

theorem localApprox_globalInteger (v : FinitePrime K) (n : ℕ) (x : LocalIntegers v) :
    ∃ b : 𝓞 K, localValuation v ((algebraMap (𝓞 K) (LocalField v) b) - x) ≤ residueThreshold n := by
  obtain ⟨a,ha,hax⟩ := completion_approx v n x
  obtain ⟨b,d,hbd⟩ := v.exists_primeCompl_mul_eq_of_integer a ha
  have hd : IsUnit (Ideal.Quotient.mk (v.asIdeal^n) (d:𝓞 K)) :=
    Ideal.Quotient.isUnit_mk_pow_of_notMem v.asIdeal d.property
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (↑hd.unit⁻¹ : 𝓞 K ⧸ v.asIdeal^n)
  refine ⟨b*c,?_⟩
  have he : (d:𝓞 K)*c-1 ∈ v.asIdeal^n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,hc,IsUnit.mul_val_inv,map_one,sub_self]
  have hval := (v.intValuation_le_pow_iff_mem _ n).mpr he
  rw [← v.valuation_of_algebraMap (K := K),← localValuation_algebraMap] at hval
  have hbc : algebraMap (𝓞 K) K (b*c) - a =
      a * algebraMap (𝓞 K) K ((d:𝓞 K)*c-1) := by
    rw [map_mul,map_sub,map_mul,map_one,← hbd]
    ring
  have hh : localValuation v (algebraMap (𝓞 K) (LocalField v) (b*c) -
      algebraMap K (LocalField v) a) ≤ residueThreshold n := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v),← map_sub,hbc,map_mul,map_mul,
      localValuation_algebraMap v a]
    rw [residueThreshold]
    exact (mul_le_of_le_one_left zero_le ha).trans hval
  have hsum := (localValuation v).map_add
    (algebraMap (𝓞 K) (LocalField v) (b*c) - algebraMap K (LocalField v) a)
    (algebraMap K (LocalField v) a - (x:LocalField v))
  rw [sub_add_sub_cancel] at hsum
  exact hsum.trans (max_le hh hax)

def residueQuotientMap (v : FinitePrime K) (n : ℕ) :
    𝓞 K →+* (LocalIntegers v ⧸ localResidueIdeal v n) :=
  (Ideal.Quotient.mk _).comp (algebraMap (𝓞 K) (LocalIntegers v))

theorem residueQuotientMap_surjective (v : FinitePrime K) (n : ℕ) :
    Function.Surjective (residueQuotientMap v n) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := localApprox_globalInteger v n x
  refine ⟨b,?_⟩
  apply Ideal.Quotient.eq.mpr
  exact hb

theorem residueQuotientMap_ker (v : FinitePrime K) (n : ℕ) :
    RingHom.ker (residueQuotientMap v n) = v.asIdeal^n := by
  ext b
  rw [RingHom.mem_ker,residueQuotientMap,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
    mem_localResidueIdeal]
  change localValuation v (algebraMap (𝓞 K) (LocalField v) b) ≤ residueThreshold n ↔ _
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v),localValuation_algebraMap,
    v.valuation_of_algebraMap,residueThreshold,v.intValuation_le_pow_iff_mem]

def localResidueQuotientEquiv (v : FinitePrime K) (n : ℕ) :
    (𝓞 K ⧸ v.asIdeal^n) ≃+* (LocalIntegers v ⧸ localResidueIdeal v n) :=
  (Ideal.quotEquivOfEq (residueQuotientMap_ker v n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residueQuotientMap_surjective v n))

theorem localResidueQuotient_card (v : FinitePrime K) (n : ℕ) :
    Nat.card (LocalIntegers v ⧸ localResidueIdeal v n) = v.asIdeal.absNorm^n := by
  rw [← Nat.card_congr (localResidueQuotientEquiv v n).toEquiv,primePowerQuotient_card]

end SelmerRank
