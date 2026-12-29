import SelmerRank.ArchHilbert

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem normBit_mul_square_right {F : Type} [Field F] (d : Fˣ)
    (h : (quadraticNorms d).index ∣ 2) (a u : Fˣ) :
    normBit d (a*u^2) = normBit d a := by
  rw [normBit_mul d h,(normBit_eq_zero d (u^2)).mpr (square_mem_quadraticNorms d u),add_zero]

theorem normBit_close (v : FinitePrime K) (d a b : (LocalField v)ˣ)
    (h : (quadraticNorms d).index ∣ 2)
    (hab : localValuation v ((b:LocalField v)/(a:LocalField v)-1) ≤ residueThreshold (2*localNatOrder v 2+1)) :
    normBit d b = normBit d a := by
  obtain ⟨r,hr⟩ := square_of_close_one v ((b:LocalField v)/(a:LocalField v)) hab
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hr
    exact (div_ne_zero b.ne_zero a.ne_zero) hr.symm
  let u := Units.mk0 r hr0
  have he : b = a*u^2 := by
    apply Units.ext
    change (b:LocalField v) = (a:LocalField v)*r^2
    rw [hr]
    field_simp
  rw [he,normBit_mul_square_right d h]

theorem shortDisc_twist (d : Kˣ) (p : Pair K) :
    (shortCurve (twistPair d p)).Δ' = (shortCurve p).Δ' * d^6 := by
  apply Units.ext
  change (shortCurve (twistPair d p)).Δ = (shortCurve p).Δ * ((d^6:Kˣ):K)
  rw [shortCurve_discriminant,shortCurve_discriminant,Units.val_pow_eq_pow_val]
  simp only [twistPair]
  ring

theorem finiteHilbert_disc_invariant (H : HilbertInput K) (v : FinitePrime K) (d : Kˣ)
    (p q : Pair K) (h : Quotient.mk (scale K 2) p = Quotient.mk (scale K 2) q) :
    finiteHilbertBit v d (shortCurve p).Δ' = finiteHilbertBit v d (shortCurve q).Δ' := by
  obtain ⟨u,hu⟩ := scale_eq_twistPair (Quotient.exact h)
  rw [hu,shortDisc_twist]
  unfold finiteHilbertBit
  rw [map_mul,map_pow,map_pow,show (finiteUnitsMap v u ^ 2)^6 = (finiteUnitsMap v u ^ 6)^2 by rw [← pow_mul,← pow_mul],
    normBit_mul_square_right _ (H.finite_index v d)]

def localTwistEquation (v : FinitePrime K) (d : Kˣ)
    (p : LocalIntegers v × LocalIntegers v) : WeierstrassCurve (LocalField v) :=
  let u := algebraMap K (LocalField v) (d:K)
  ⟨0,0,0,u^2*(p.1:LocalField v),u^3*(p.2:LocalField v)⟩

theorem classLocalPair_twist_equation (v : FinitePrime K) (E : IsoClass K) (d : Kˣ) :
    localTwistEquation v d (classLocalPair v E) =
      (shortCurve (twistPair d (primitiveRepresentative v E)))⁄(LocalField v) := by
  ext <;> simp [localTwistEquation,shortCurve,twistPair,classLocalPair,WeierstrassCurve.baseChange]

theorem classLocalPair_twist_conductor (hC : LocalConductorInput K) (v : FinitePrime K)
    (E : IsoClass K) (d : Kˣ) :
    localConductorExponent v hC (localTwistEquation v d (classLocalPair v E)) =
      (actualConductorData hC).exponent (twist (squareClass d) E) v := by
  rw [classLocalPair_twist_equation]
  apply (actualConductor_representative v hC _ _ ?_).symm
  rw [← twist_pair_mk,primitiveRepresentative_class]

theorem classLocalPair_twist_rootBit {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (v : FinitePrime K) (E : IsoClass K) (d : Kˣ) :
    R.bit v (localTwistEquation v d (classLocalPair v E)) =
      finiteRootBit R (twist (squareClass d) E) v := by
  rw [classLocalPair_twist_equation]
  apply (finiteRootBit_representative R v _ _ ?_).symm
  rw [← twist_pair_mk,primitiveRepresentative_class]

def localDiscUnit (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) : (LocalField v)ˣ :=
  if h : (localEquation v p).Δ ≠ 0 then Units.mk0 _ h else 1

theorem classLocalPair_discUnit (v : FinitePrime K) (E : IsoClass K) :
    localDiscUnit v (classLocalPair v E) = finiteUnitsMap v (shortCurve (primitiveRepresentative v E)).Δ' := by
  unfold localDiscUnit
  rw [dite_eq_left (localEquation_nonsingular v _ (classLocalPair_nonsingular v E))]
  apply Units.ext
  rw [Units.val_mk0,classLocalPair_equation]
  exact map_Δ _ _

theorem ramifiedRatioBit_local {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) :
    ramifiedRatioBit R E d v =
      R.bit v (localTwistEquation v d (classLocalPair v E)) +
      R.bit v (localEquation v (classLocalPair v E)) +
        normBit (finiteUnitsMap v d) (localDiscUnit v (classLocalPair v E)) := by
  unfold ramifiedRatioBit
  rw [classLocalPair_twist_rootBit,classLocalPair_equation,
    ← finiteRootBit_representative R v E _ (primitiveRepresentative_class v E),
    classLocalPair_discUnit]
  congr 1
  exact finiteHilbert_disc_invariant H v d E.out (primitiveRepresentative v E)
    ((Quotient.out_eq E).trans (primitiveRepresentative_class v E).symm)

end SelmerRank
