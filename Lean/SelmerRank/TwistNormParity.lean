import SelmerRank.QuadraticExtension
import SelmerRank.RankCorankTransfer
import SelmerRank.CorankArithmetic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField BigOperators Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def negativeDiscUnit (E : IsoClass K) : Kˣ := -(shortCurve E.out).Δ'

def finiteTwistNormIndex (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) : ℕ :=
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  localNormIndex (finiteUnitsMap v d) (localClassCurve v E)

def archTwistNormIndex (E : IsoClass K) (d : Kˣ) (v : NumberField.InfinitePlace K) : ℕ :=
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  localNormIndex (archUnitsMap v d) ((shortCurve E.out)⁄v.Completion)

/-- Dokchitser-Dokchitser Theorem 1.5 (characteristic zero).
The norm quotient is the actual quotient of points by ellipticNorm;
the two archimedean local signs multiply to +1. -/
def KramerTunnellParityInput : Prop :=
  ∀ E : IsoClass K, ∀ d : Kˣ,
    (∀ v : FinitePrime K, (finiteTwistNormIndex E d v : ZMod 2) =
      finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v +
        finiteHilbertBit v d (negativeDiscUnit E)) ∧
    (∀ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v : ZMod 2) =
        archHilbertBit v d (negativeDiscUnit E))

theorem localNormBit_support (H : HilbertInput K) (h : KramerTunnellParityInput R)
    (E : IsoClass K) (d : Kˣ) :
    (fun v => (finiteTwistNormIndex E d v : ZMod 2)).HasFiniteSupport := by
  have hf := ((finiteRootBit_support R (twist (squareClass d) E)).add (finiteRootBit_support R E)).add
    (finiteHilbert_support H d (negativeDiscUnit E))
  exact (funext (h E d).1).symm ▸ hf

theorem global_norm_bit (H : HilbertInput K) (h : KramerTunnellParityInput R)
    (E : IsoClass K) (d : Kˣ) :
    (∑ᶠ v, (finiteTwistNormIndex E d v : ZMod 2)) +
      (∑ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v : ZMod 2)) =
      globalRootBit R (twist (squareClass d) E) + globalRootBit R E := by
  have hf : (fun v => finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v).HasFiniteSupport :=
    (finiteRootBit_support R (twist (squareClass d) E)).add (finiteRootBit_support R E)
  have hg := finiteHilbert_support H d (negativeDiscUnit E)
  simp_rw [(h E d).1,(h E d).2]
  rw [finsum_add_distrib hf hg,add_assoc,H.reciprocity,add_zero,globalRootBit_twist_add]

/-- The global corank addition and Kramer's norm formula are kept as
an explicit remaining comparison of the actual infinite Selmer groups. -/
def KramerCorankComparison (m : IsoClass K → ℕ) : Prop :=
  ∀ E : IsoClass K, ∀ d : Kˣ, ((m (twist (squareClass d) E) + m E : ℕ) : ZMod 2) =
    (∑ᶠ v, (finiteTwistNormIndex E d v : ZMod 2)) +
      (∑ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v : ZMod 2))

theorem pow_neg_one_bit (n : ℕ) :
    (-1:ℝ)^n = rootSign (decide ((n:ZMod 2)=1)) := by
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h|h
  · have hh : (n:ZMod 2)=0 := by rw [← ZMod.natCast_mod n 2,h]; rfl
    norm_num [hh,rootSign,paritySign,parity,h]
  · have hh : (n:ZMod 2)=1 := by rw [← ZMod.natCast_mod n 2,h]; rfl
    norm_num [hh,rootSign,paritySign,parity,h]

theorem relativeParity_of_norm_formula (H : HilbertInput K) (hKT : KramerTunnellParityInput R)
    (m : IsoClass K → ℕ) (hK : KramerCorankComparison m)
    (Γ : FiniteTwistGroup K) : RelativeParity (rootFamily R) (twistPartition Γ.val) m := by
  apply relativeParity_of_root_twists
  intro p q d hd hp hq hA hB
  let E : IsoClass K := pairClass p
  have he : pairClass q = twist (squareClass d) E := by
    have hq' : q = twistPair d p := Subtype.ext (Prod.ext hA hB)
    rw [hq']
    exact (twist_pair_mk d p).symm
  change (-1:ℝ)^(m E+m (pairClass q)) = rootSign (rootNegative R E)*rootSign (rootNegative R (pairClass q))
  rw [he,pow_neg_one_bit,Nat.cast_add,add_comm (m E:ZMod 2),← Nat.cast_add,hK,global_norm_bit R H hKT]
  unfold rootNegative
  generalize globalRootBit R E = a
  generalize globalRootBit R (twist (squareClass d) E) = b
  have hbit : ∀ a b : ZMod 2, decide (a+b=1) = (decide (b=1) ^^ decide (a=1)) := by decide
  rw [hbit]
  cases decide (a=1) <;> cases decide (b=1) <;> norm_num [rootSign]

end SelmerRank
