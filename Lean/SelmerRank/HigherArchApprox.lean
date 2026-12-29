import SelmerRank.HigherMassSum
import SelmerRank.HigherArchShell

/-! A uniform truncation estimate for a finite family of distinct
rational orbits with one common archimedean radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible QuarticPoint
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

def multiplicityFour (x : I → Fin 20 → K) (r : I → Vectors K 20)
    (W : Set (QuadricWeilBeta.Arch K)) (i : I) (q : Class K) (g : QuadricWeilBeta.Arch K) :=
  ∑' y : IntegralOrbitPoint (G:=GroupFour K) (x i) (integralFour q),
    weightOf (r i) (embed y.val) g W

theorem familyFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (F S : Class K → Set (QuadricWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) (hS : ∀ q, MeasurableSet (S q))
    (W : Set (QuadricWeilBeta.Arch K)) (hw : MeasurableSet W)
    (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K)
    (hu : ∀ i, u i • r i = embed (x i))
    (hd : ∀ i, quadricDiscriminant (x i) ≠ 0)
    (hl : ∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v))
    (hx : ∀ i, exactFour (x i)) (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j)
    [hst : ∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))]
    (H Z ε : ℝ) (hZ : 1 ≤ Z) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24))
    (C : Class K → ℝ) (hC : ∀ q, 0 ≤ C q)
    (ht : ∀ q, (∫⁻ g in F q \ S q,
        tally actFour (pointsFour q exactFour) W H (Real.log Z/24) g ∂gauge K) ≤
        ENNReal.ofReal (C q * Z^(((20:ℝ)-ε)/24))) :
    let A := bodyMass (gauge K) F S (fun i => ENNReal.ofReal (localWeight (x i))) (multiplicityFour x r W)
    let M := gauge K W⁻¹ * ∑ i, (Nat.card (stabilizer (GroupFour K) (x i)):ℝ≥0∞)⁻¹
    A ≤ M ∧ M ≤ A + ENNReal.ofReal ((∑ q, C q)*Z^(((20:ℝ)-ε)/24)) := by
  refine sum_error (gauge K) F S hS _ _ _ _ (fun i => ?_) C hC _
    (Real.rpow_nonneg (zero_le_one.trans hZ) _) fun q => ?_
  · exact massFour hW F hF W hw (r i) (x i) (u i) (hu i) (hd i) (hl i)
  · have hwt (i : I) : ENNReal.ofReal (localWeight (x i)) ≤ 1 := by
      rw [weight_eq (x i) (hd i),← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      by_cases h : Nat.card (Admissible (x i)) = 0
      · simp [h]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by positivity)
    exact (shell_tailFour q W hw H (Real.log Z/24) x r _ hx hr hdis hwt _).trans (ht q)

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

def multiplicityFive (x : I → Fin 50 → K) (r : I → Vectors K 50)
    (W : Set (PfaffianWeilBeta.Arch K)) (i : I) (q : Class K) (g : PfaffianWeilBeta.Arch K) :=
  ∑' y : IntegralOrbitPoint (G:=GroupFive K) (x i) (integralFive q),
    weightOf (r i) (embed y.val) g W

theorem familyFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (F S : Class K → Set (PfaffianWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) (hS : ∀ q, MeasurableSet (S q))
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : MeasurableSet W)
    (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K)
    (hu : ∀ i, u i • r i = embed (x i))
    (hd : ∀ i, pfaffianDiscriminant (x i) ≠ 0)
    (hl : ∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v))
    (hx : ∀ i, exactFive (x i)) (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
    [hst : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
    [hsx : ∀ i, Finite (stabilizer (GroupFive K) (x i))]
    (H Z ε : ℝ) (hZ : 1 ≤ Z) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60))
    (C : Class K → ℝ) (hC : ∀ q, 0 ≤ C q)
    (ht : ∀ q, (∫⁻ g in F q \ S q,
        tally actFive (pointsFive q exactFive) W H (Real.log Z/60) g ∂gauge K) ≤
        ENNReal.ofReal (C q * Z^(((50:ℝ)-ε)/60))) :
    let A := bodyMass (gauge K) F S (fun i => ENNReal.ofReal (localWeight (x i))) (multiplicityFive x r W)
    let M := gauge K W⁻¹ * ∑ i, (Nat.card (stabilizer (GroupFive K) (x i)):ℝ≥0∞)⁻¹
    A ≤ M ∧ M ≤ A + ENNReal.ofReal ((∑ q, C q)*Z^(((50:ℝ)-ε)/60)) := by
  refine sum_error (gauge K) F S hS _ _ _ _ (fun i => ?_) C hC _
    (Real.rpow_nonneg (zero_le_one.trans hZ) _) fun q => ?_
  · exact massFive hW hInv F hF W hw (r i) (x i) (u i) (hu i) (hd i) (hl i)
  · have hwt (i : I) : ENNReal.ofReal (localWeight (x i)) ≤ 1 := by
      rw [weight_eq hInv (x i) (hd i),← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      by_cases h : Nat.card (Admissible (x i)) = 0
      · simp [h]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by positivity)
    exact (shell_tailFive q W hw H (Real.log Z/60) x r _ hx hr hdis hwt _).trans (ht q)

end Five


section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

structure CoverFour (q : Class K) where
  I : Type
  [finite : Fintype I]
  B : BandData (QuadricWeilBeta.Arch K) fourTorus
  hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P
  δ : I → GroupFour K
  cover_all : ∀ g : QuadricWeilBeta.Arch K, ∃ γ : gammaFour q,
    (γ : QuadricWeilBeta.Arch K) * g ∈ cover B
      (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) (δ i))

attribute [local instance] CoverFour.finite

theorem uniformFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFour q)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ (F : Class K → Set (QuadricWeilBeta.Arch K)) (S : ℝ → ℝ → Class K → Set (QuadricWeilBeta.Arch K))
      (C : ℝ), 0 ≤ C ∧ (∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) ∧
      (∀ Z ε q, IsCompact (S Z ε q)) ∧
      ∀ {I : Type} [Fintype I]
        (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K)
        (_hu : ∀ i, u i • r i = embed (x i))
        (_hd : ∀ i, quadricDiscriminant (x i) ≠ 0)
        (_hl : ∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v))
        (_hx : ∀ i, exactFour (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)),
        let A := bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i))) (multiplicityFour x r W)
        let M := gauge K W⁻¹ * ∑ i, (Nat.card (stabilizer (GroupFour K) (x i)):ℝ≥0∞)⁻¹
        A ≤ M ∧ M ≤ A + ENNReal.ofReal (C*Z^(((20:ℝ)-ε)/24)) := by
  have h (q : Class K) := exact_tailFour hW (D q).B (D q).hu W hw H hH q (D q).δ (D q).cover_all
  choose F hF hm hdom C hC ht using h
  let S := fun Z ε q => core (D q).B (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i))
    (spacing K 4) (ε*(Real.log Z/24))
  have hk (Z ε : ℝ) (q : Class K) : IsCompact (S Z ε q) :=
    compact_core (D q).B _ (spacing_pos 4 (by decide)) _
  refine ⟨F,S,∑ q, C q,Finset.sum_nonneg (fun q _ => hC q),hdom,hk,?_⟩
  intro I _ x r u hu hd hl hx hdis hst Z ε hZ he hr
  exact familyFour hW F (S Z ε) hdom (fun q => (hk Z ε q).isClosed.measurableSet)
    W hw.isClosed.measurableSet x r u hu hd hl hx hdis H Z ε hZ hr C hC
    (fun q => (ht q Z ε hZ he).2)

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

structure CoverFive (q : Class K) where
  I : Type
  [finite : Fintype I]
  B : BandData (PfaffianWeilBeta.Arch K) fiveTorus
  hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P
  δ : I → GroupFive K
  cover_all : ∀ g : PfaffianWeilBeta.Arch K, ∃ γ : gammaFive q,
    (γ : PfaffianWeilBeta.Arch K) * g ∈ cover B
      (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) (δ i))

attribute [local instance] CoverFive.finite

theorem uniformFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (D : ∀ q : Class K, CoverFive q)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ (F : Class K → Set (PfaffianWeilBeta.Arch K)) (S : ℝ → ℝ → Class K → Set (PfaffianWeilBeta.Arch K))
      (C : ℝ), 0 ≤ C ∧ (∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) ∧
      (∀ Z ε q, IsCompact (S Z ε q)) ∧
      ∀ {I : Type} [Fintype I]
        (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K)
        (_hu : ∀ i, u i • r i = embed (x i))
        (_hd : ∀ i, pfaffianDiscriminant (x i) ≠ 0)
        (_hl : ∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v))
        (_hx : ∀ i, exactFive (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
        [_hsx : ∀ i, Finite (stabilizer (GroupFive K) (x i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)),
        let A := bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i))) (multiplicityFive x r W)
        let M := gauge K W⁻¹ * ∑ i, (Nat.card (stabilizer (GroupFive K) (x i)):ℝ≥0∞)⁻¹
        A ≤ M ∧ M ≤ A + ENNReal.ofReal (C*Z^(((50:ℝ)-ε)/60)) := by
  have h (q : Class K) := exact_tailFive hW (D q).B (D q).hu W hw H hH q (D q).δ (D q).cover_all
  choose F hF hm hdom C hC ht using h
  let S := fun Z ε q => core (D q).B (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i))
    (spacing K 5) (ε*(Real.log Z/60))
  have hk (Z ε : ℝ) (q : Class K) : IsCompact (S Z ε q) :=
    compact_core (D q).B _ (spacing_pos 5 (by decide)) _
  refine ⟨F,S,∑ q, C q,Finset.sum_nonneg (fun q _ => hC q),hdom,hk,?_⟩
  intro I _ x r u hu hd hl hx hdis hst hsx Z ε hZ he hr
  exact familyFive hW hInv F (S Z ε) hdom (fun q => (hk Z ε q).isClosed.measurableSet)
    W hw.isClosed.measurableSet x r u hu hd hl hx hdis H Z ε hZ hr C hC
    (fun q => (ht q Z ε hZ he).2)

end Five

end SelmerRank.HigherSiegel
