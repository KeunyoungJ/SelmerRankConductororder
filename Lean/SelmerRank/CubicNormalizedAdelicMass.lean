import SelmerRank.CubicClassFinite
import SelmerRank.CubicBetaDomain

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicNormalizedIntegralOrbits (f : TernaryCubic K) :=
  BetaIntegralOrbits (cubicAdelicDiagonal (K := K)) cubicAdelicU f cubicAdelicModel
    cubicAdelicIntegral (cubicAdelicNormalizedBeta (K := K))

def cubicNormalizedOrbitMass (f : TernaryCubic K) : ℝ :=
  cubicAdelicLocalWeight f *
    ∑ᶠ q : CubicNormalizedIntegralOrbits f,
      (1:ℝ) / Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta (K := K) q.1)) q.2.out.val)

/-- Arithmetic mass of an actual rational cubic orbit, using the full finite-place
coset counts and the stabilizers of the actual integral quotient. -/
theorem cubicNormalizedOrbitMass_eq (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (ha : ∀ v : FinitePrime K, ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v)
    [Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f)] :
    Finite (CubicNormalizedIntegralOrbits f) ∧
      cubicNormalizedOrbitMass f = (1:ℝ) / Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f) := by
  obtain ⟨hfin,hne,hcard⟩ := cubicAdelicAdmissible_card hInv f hd ha
  let : Finite (CubicAdelicAdmissible f) := hfin
  let : Nonempty (CubicAdelicAdmissible f) := hne
  obtain ⟨hF,hMass⟩ := betaIntegralOrbit_normalized_mass cubicAdelicDiagonal cubicAdelicU
    f cubicAdelicModel cubicAdelicIntegral cubicAdelicIntegral_smul_iff cubicAdelicModel_smul
    cubicAdelicNormalizedBeta cubicAdelicNormalizedBeta_cover cubicAdelicNormalizedBeta_unique
  refine ⟨hF,?_⟩
  let : Finite (CubicNormalizedIntegralOrbits f) := hF
  let : Fintype (CubicNormalizedIntegralOrbits f) := Fintype.ofFinite _
  have hW : cubicAdelicLocalWeight f = (1:ℝ) / Nat.card (CubicAdelicAdmissible f) := by
    unfold cubicAdelicLocalWeight
    rw [hcard,Nat.cast_finprod']
    simp only [one_div,finprod_inv_distrib]
  rw [cubicNormalizedOrbitMass,hW,finsum_eq_sum_of_fintype]
  exact hMass


theorem cubicNormalizedOrbitMass_eq_actual (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (ha : ∀ v : FinitePrime K, ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v)
    [Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f)] :
    cubicNormalizedOrbitMass f = cubicActualOrbitMass f :=
  (cubicNormalizedOrbitMass_eq hInv f hd ha).2.trans (cubicActualOrbitMass_eq hInv f hd ha).2.symm

/-- Choose a reduction domain for each normalized representative with finite total volume. -/
theorem cubicNormalizedDomains (hO : CubicOrrSiegelCoverInput K) :
    ∃ F : ∀ q : CubicAdelicClass K, CubicSiegel.BetaDomain (cubicAdelicNormalizedBeta q),
      (∀ q, 0 < cubicArchHaarMeasure K (F q).F) ∧
      (∑' q, cubicArchHaarMeasure K (F q).F) ≠ ⊤ := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  let F := fun q : CubicAdelicClass K =>
    Classical.choice (CubicSiegel.betaDomain_nonempty hO (cubicAdelicNormalizedBeta q))
  refine ⟨F,fun q => (F q).volume_pos,?_⟩
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr (fun q _ => (F q).finite)

end SelmerRank
