import SelmerRank.CubicAdelicAdmissible
import SelmerRank.CubicIntegralGroup
import Mathlib.GroupTheory.DoubleCoset

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicAdelicClass (K : Type) [Field K] [NumberField K] :=
  DoubleCoset.Quotient (cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K))
    (cubicAdelicDiagonal (K:=K)).range

def cubicAdelicBeta (q : CubicAdelicClass K) : CubicFiniteAdeles K := q.out

theorem cubicAdelicBeta_cover (l : CubicFiniteAdeles K) :
    ∃ i : CubicAdelicClass K,∃ u : cubicAdelicU (K:=K),∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      l=(u:CubicFiniteAdeles K)*cubicAdelicBeta i*cubicAdelicDiagonal g := by
  let i := DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range l
  have h : DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range
      (cubicAdelicBeta i)=DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range l :=
    DoubleCoset.out_eq' i
  obtain ⟨u,hu,k,hk,he⟩ := DoubleCoset.eq.mp h
  obtain ⟨g,rfl⟩ := hk
  exact ⟨i,⟨u,hu⟩,g,he⟩

theorem cubicAdelicBeta_unique (i i' : CubicAdelicClass K)
    (h : ∃ u : cubicAdelicU (K:=K),∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      cubicAdelicBeta i'=(u:CubicFiniteAdeles K)*cubicAdelicBeta i*cubicAdelicDiagonal g) :
    i=i' := by
  obtain ⟨u,g,h⟩ := h
  have he : DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range
      (cubicAdelicBeta i)=DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range
        (cubicAdelicBeta i') :=
    DoubleCoset.eq.mpr ⟨u.val,u.property,cubicAdelicDiagonal g,⟨g,rfl⟩,h⟩
  exact (DoubleCoset.out_eq' i).symm.trans (he.trans (DoubleCoset.out_eq' i'))

abbrev CubicActualIntegralOrbits (f : TernaryCubic K) :=
  BetaIntegralOrbits (cubicAdelicDiagonal (K := K)) cubicAdelicU f cubicAdelicModel
    cubicAdelicIntegral (cubicAdelicBeta (K := K))

def cubicAdelicLocalWeight (f : TernaryCubic K) : ℝ :=
  ∏ᶠ v : FinitePrime K, (1:ℝ) / Nat.card (LocalCubicAdmissible v (cubicAdelicModel f v))

def cubicActualOrbitMass (f : TernaryCubic K) : ℝ :=
  cubicAdelicLocalWeight f *
    ∑ᶠ q : CubicActualIntegralOrbits f,
      (1:ℝ) / Nat.card (stabilizer (cubicBetaGroup (cubicAdelicBeta (K := K) q.1)) q.2.out.val)

/-- Arithmetic mass of an actual rational cubic orbit, using the full finite-place
coset counts and the stabilizers of the actual integral quotient. -/
theorem cubicActualOrbitMass_eq (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (ha : ∀ v : FinitePrime K, ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v)
    [Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f)] :
    Finite (CubicActualIntegralOrbits f) ∧
      cubicActualOrbitMass f = (1:ℝ) / Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f) := by
  obtain ⟨hfin,hne,hcard⟩ := cubicAdelicAdmissible_card hInv f hd ha
  let : Finite (CubicAdelicAdmissible f) := hfin
  let : Nonempty (CubicAdelicAdmissible f) := hne
  obtain ⟨hF,hMass⟩ := betaIntegralOrbit_normalized_mass cubicAdelicDiagonal cubicAdelicU
    f cubicAdelicModel cubicAdelicIntegral cubicAdelicIntegral_smul_iff cubicAdelicModel_smul
    cubicAdelicBeta cubicAdelicBeta_cover cubicAdelicBeta_unique
  refine ⟨hF,?_⟩
  let : Finite (CubicActualIntegralOrbits f) := hF
  let : Fintype (CubicActualIntegralOrbits f) := Fintype.ofFinite _
  have hW : cubicAdelicLocalWeight f = (1:ℝ) / Nat.card (CubicAdelicAdmissible f) := by
    unfold cubicAdelicLocalWeight
    rw [hcard,Nat.cast_finprod']
    simp only [one_div,finprod_inv_distrib]
  rw [cubicActualOrbitMass,hW,finsum_eq_sum_of_fintype]
  exact hMass

end SelmerRank
