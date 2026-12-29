import SelmerRank.QuarticGlobalOrbitBound

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticLocalDiscOrder_eq_coeffOrder (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (v : FinitePrime K) (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) :
    (quarticLocalDiscOrder f v hf:ℤ)=coeffOrder v f.discInvariant := by
  let g := f.map (algebraMap K (LocalField v))
  let d := (g.integralLift v hf).discInvariant
  have hd' : d≠0 := by
    intro h
    have he := g.integralLift_discInvariant v hf
    change (d:LocalField v)=g.discInvariant at he
    rw [h,ZeroMemClass.coe_zero,BinaryQuartic.map_discInvariant] at he
    exact (map_ne_zero _).mpr hd he.symm
  have h := localNatOrder_val v d hd'
  rw [g.integralLift_discInvariant v hf,BinaryQuartic.map_discInvariant,
    localValuation_algebraMap_exp v hd,residueThreshold,WithZero.exp_injective.eq_iff] at h
  change -coeffOrder v f.discInvariant=-(quarticLocalDiscOrder f v hf:ℤ) at h
  omega

def quarticDiscSupport (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (hf : ∀ v : FinitePrime K, (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) : Finset (FinitePrime K) :=
  (show {v : FinitePrime K | quarticLocalDiscOrder f v (hf v)≠0}.Finite from by
    apply (eventually_cofinite.mp (ordPrime_cofinite (K:=K) (Units.mk0 f.discInvariant hd))).subset
    intro v hv h
    exact hv (by
      have he := quarticLocalDiscOrder_eq_coeffOrder f hd v (hf v)
      change (quarticLocalDiscOrder f v (hf v):ℤ)=coeffOrder v ((Units.mk0 f.discInvariant hd:Kˣ):K) at he
      rw [coeffOrder_unit] at he
      omega)).toFinset

theorem mem_quarticDiscSupport (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (hf : ∀ v : FinitePrime K, (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) (v : FinitePrime K) :
    v∈quarticDiscSupport f hd hf ↔ quarticLocalDiscOrder f v (hf v)≠0 :=
  Set.Finite.mem_toFinset _

end SelmerRank
