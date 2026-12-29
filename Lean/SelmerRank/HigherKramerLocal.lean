import SelmerRank.HigherMeanRank
import SelmerRank.SquareTwistParity
import SelmerRank.LocalOppositeSigns

/-! Specialize the local norm parity formula to the ramified good
reduction calculation and to the localizations of a global class. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def localShort {F : Type} [Field F] (a b : F) : WeierstrassCurve F := ⟨0,0,0,a,b⟩

def localShortTwist {F : Type} [Field F] (a b : F) (d : Fˣ) : WeierstrassCurve F :=
  localShort (d.val^2*a) (d.val^3*b)

/-- Local Kramer–Tunnell formula for nonsplit quadratic extensions,
using the point norm and the short equation discriminant. -/
def KramerTunnellFiniteInput : Prop :=
  ∀ (v : FinitePrime K) (a b : LocalField v) (d : (LocalField v)ˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ d.val) (hd : (localShort a b).Δ ≠ 0),
      (quadraticNormDimension d h (localShort a b) : ZMod 2) =
        R.bit v (localShortTwist a b d) + R.bit v (localShort a b) +
          normBit d (-1 * Units.mk0 _ hd)

/-- The archimedean sign product for quadratic twists is +1. -/
def KramerTunnellArchInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : InfinitePlace K) (a b : v.Completion) (d : v.Completionˣ),
    letI : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : v.Completion, z^2 ≠ d.val) (hd : (localShort a b).Δ ≠ 0),
      (quadraticNormDimension d h (localShort a b) : ZMod 2) = normBit d (-1 * Units.mk0 _ hd)

theorem quadratic_dimension_of_card {F : Type} [Field F] [CharZero F] (d : Fˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F) (n : ℕ)
    (hc : Nat.card (quadraticNormQuotient d h W) = 2^n) :
    quadraticNormDimension d h W = n := by
  have : Finite (quadraticNormQuotient d h W) := Nat.finite_of_card_ne_zero
    (by rw [hc]; positivity)
  have he := prime_module_card 2 (quadraticNormQuotient_two_kills d h W)
  rw [hc] at he
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective he.symm

theorem kramer_good_of_local (hKT : KramerTunnellFiniteInput R) : KramerTunnellGoodInput R := by
  intro v d hodd p n _ hgood hc
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hd : (localEquation v p).Δ ≠ 0 := by
    intro e
    rw [e,map_zero] at hgood
    exact zero_ne_one hgood
  have hs : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v d).val :=
    odd_order_local_nonsquare v d hodd
  have he := hKT v p.1 p.2 (finiteUnitsMap v d) hs hd
  have hn := quadratic_dimension_of_card (finiteUnitsMap v d) hs (localEquation v p) n hc
  rw [localDiscUnit,dite_eq_left hd,←hn]
  exact he.symm


theorem kramer_finite_of_local (hKT : KramerTunnellFiniteInput R)
    (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) :
    (finiteTwistNormIndex E d v : ZMod 2) =
      finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v +
        finiteHilbertBit v d (negativeDiscUnit E) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let u := finiteUnitsMap v d
  let W := localClassCurve v E
  have hd : W.Δ ≠ 0 := localClassCurve_disc_ne_zero v E
  have ht : finiteRootBit R (twist (squareClass d) E) v =
      R.bit v (localShortTwist W.a₄ W.a₆ u) := by
    rw [finiteRootBit_representative R v _ (twistPair d E.out)
      (by rw [←twist_pair_mk,Quotient.out_eq])]
    congr 1
    ext <;> simp [localShortTwist,localShort,W,u,localClassCurve,shortCurve,twistPair,
      WeierstrassCurve.baseChange,finiteUnitsMap]
  have hs : finiteHilbertBit v d (negativeDiscUnit E) = normBit u (-1 * Units.mk0 _ hd) := by
    unfold finiteHilbertBit
    congr 1
    apply Units.ext
    rw [Units.val_mul,Units.val_mk0,Units.val_neg,Units.val_one,neg_mul,one_mul]
    change algebraMap K (LocalField v) (-(shortCurve E.out).Δ) = -W.Δ
    rw [map_neg]
    exact congrArg Neg.neg (map_Δ _ _).symm
  rw [ht,hs]
  change (localNormIndex u W : ZMod 2) = _
  by_cases h : ∀ z : LocalField v, z^2 ≠ u.val
  · rw [localNormIndex,dite_eq_left h]
    exact hKT v W.a₄ W.a₆ u h hd
  · push Not at h
    obtain ⟨r,hr⟩ := h
    have hr₀ : r ≠ 0 := fun hz => u.ne_zero (by rw [←hr,hz,zero_pow (by decide)])
    let z := Units.mk0 r hr₀
    have hsq : u = z^2 := Units.ext hr.symm
    have hc : localShortTwist W.a₄ W.a₆ u = (⟨z⁻¹,0,0,0⟩ : VariableChange (LocalField v)) • W := by
      rw [hsq]
      ext <;> simp [localShortTwist,localShort,W,localClassCurve,shortCurve,
        WeierstrassCurve.baseChange,variableChange_def] <;> exact Or.inl (by rw [←pow_mul])
    rw [localNormIndex_split _ _ r hr,hc,R.change v W _ hd,hsq,normBit_split _ _ (by norm_num),
      Nat.cast_zero,add_zero,finiteRootBit,←two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]


theorem kramer_arch_of_local (hKT : KramerTunnellArchInput K)
    (E : IsoClass K) (d : Kˣ) (v : InfinitePlace K) :
    (archTwistNormIndex E d v : ZMod 2) = archHilbertBit v d (negativeDiscUnit E) := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  let u := archUnitsMap v d
  let W := (shortCurve E.out)⁄v.Completion
  have hd : W.Δ ≠ 0 := by
    rw [show W.Δ = algebraMap K v.Completion (shortCurve E.out).Δ from map_Δ _ _]
    exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr (shortCurve E.out).Δ'.ne_zero
  have hs : archHilbertBit v d (negativeDiscUnit E) = normBit u (-1 * Units.mk0 _ hd) := by
    unfold archHilbertBit
    congr 1
    apply Units.ext
    rw [Units.val_mul,Units.val_mk0,Units.val_neg,Units.val_one,neg_mul,one_mul]
    change algebraMap K v.Completion (-(shortCurve E.out).Δ) = -W.Δ
    rw [map_neg]
    exact congrArg Neg.neg (map_Δ _ _).symm
  rw [hs]
  change (localNormIndex u W : ZMod 2) = _
  by_cases h : ∀ z : v.Completion, z^2 ≠ u.val
  · rw [localNormIndex,dite_eq_left h]
    exact hKT v W.a₄ W.a₆ u h hd
  · push Not at h
    obtain ⟨r,hr⟩ := h
    have hr₀ : r ≠ 0 := fun hz => u.ne_zero (by rw [←hr,hz,zero_pow (by decide)])
    let z := Units.mk0 r hr₀
    have hsq : u = z^2 := Units.ext hr.symm
    rw [localNormIndex_split _ _ r hr,hsq,normBit_split _ _ (by norm_num),Nat.cast_zero]

theorem kramer_of_local (hKT : KramerTunnellFiniteInput R) (hArch : KramerTunnellArchInput K) :
    KramerTunnellNonsquare R :=
  fun E d _ => ⟨kramer_finite_of_local R hKT E d,kramer_arch_of_local hArch E d⟩

end SelmerRank.HigherRecord
