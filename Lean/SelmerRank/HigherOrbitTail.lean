import SelmerRank.HigherPfaffianGood
import SelmerRank.HigherNormalizedApprox

/-! Uniform estimates with an orbit-stable predicate whose elements
satisfy the support exclusion used by the cusp estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal Pointwise Topology
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible QuarticPoint PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction CoverFive.finite
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

theorem exact_tailFive_for (P : (Fin 50 → K) → Prop) (hP : ∀ x, P x → Good cuspData5 x)
    (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : PfaffianWeilBeta.Class K) (δ : I → PfaffianWeilGroup.GroupFive K)
    (hcov : ∀ g : PfaffianWeilBeta.Arch K, ∃ γ : PfaffianWeilBeta.gamma (PfaffianWeilBeta.beta q),
      (γ : PfaffianWeilBeta.Arch K) * g ∈ cover B (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) (δ i))) :
    let D := fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) (δ i)
    ∃ F : Set (PfaffianWeilBeta.Arch K), F ⊆ cover B D ∧ MeasurableSet F ∧
      IsFundamentalDomain (PfaffianWeilBeta.gamma (PfaffianWeilBeta.beta q)) F (PfaffianWeilBeta.gauge K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
        let S := core B D (spacing K 5) (ε*(Real.log Z/60))
        IsCompact S ∧ (∫⁻ g in F \ S, tally actFive (pointsFive q (OrbitFive P)) W H
          (Real.log Z/60) g ∂PfaffianWeilBeta.gauge K) ≤ ENNReal.ofReal (C * Z^(((50:ℝ)-ε)/60)) := by
  let := PfaffianWeilBeta.gauge_haar hW
  let := PfaffianWeilBeta.gamma_discrete (PfaffianWeilBeta.beta q)
  let : Countable (PfaffianWeilBeta.gamma (PfaffianWeilBeta.beta q)) :=
    countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  obtain ⟨F,hF,hMeas,hdom⟩ := domain B _ (PfaffianWeilBeta.gauge K) _ hcov
  obtain ⟨C,hC,h⟩ := beta_tailFive hW B hu W hw H hH q (OrbitFive P) δ
    (fun i x hx => hP _ (hx (δ i)⁻¹))
  exact ⟨F,hF,hMeas,hdom,C,hC,fun Z ε hZ he =>
    ⟨compact_core B _ (spacing_pos 5 (by decide)) _,h F hF Z ε hZ he⟩⟩

theorem shell_tailFive_for (P : (Fin 50 → K) → Prop) (q : PfaffianWeilBeta.Class K) (W : Set (PfaffianWeilBeta.Arch K))
    (hW : MeasurableSet W) (H t : ℝ) (x : I → Fin 50 → K) (r : I → Vectors K 50) (w : I → ℝ≥0∞)
    (hx : ∀ i, (OrbitFive P) (x i)) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
    [∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
    (hw : ∀ i, w i ≤ 1) (F : Set (PfaffianWeilBeta.Arch K)) :
    (∑ i, w i * ∫⁻ g in F, ∑' y : IntegralOrbitPoint (G:=GroupFive K) (x i) (integralFive q),
      weightOf (r i) (embed y.val) g W ∂gauge K) ≤
      ∫⁻ g in F, tally actFive (pointsFive q (OrbitFive P)) W H t g ∂gauge K :=
  shell_integral actFive archActionFive_smul (OrbitFive P) (integralFive q) W hW H t x r w hx
    (fun a y => (orbit_five_smul P a y).mpr) hr hdis hw (gauge K) F

theorem familyFive_for (P : (Fin 50 → K) → Prop) (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (F S : Class K → Set (PfaffianWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) (hS : ∀ q, MeasurableSet (S q))
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : MeasurableSet W)
    (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K)
    (hu : ∀ i, u i • r i = embed (x i))
    (hd : ∀ i, pfaffianDiscriminant (x i) ≠ 0)
    (hl : ∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v))
    (hx : ∀ i, (OrbitFive P) (x i)) (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
    [hst : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
    [hsx : ∀ i, Finite (stabilizer (GroupFive K) (x i))]
    (H Z ε : ℝ) (hZ : 1 ≤ Z) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60))
    (C : Class K → ℝ) (hC : ∀ q, 0 ≤ C q)
    (ht : ∀ q, (∫⁻ g in F q \ S q,
        tally actFive (pointsFive q (OrbitFive P)) W H (Real.log Z/60) g ∂gauge K) ≤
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
    exact (shell_tailFive_for P q W hw H (Real.log Z/60) x r _ hx hr hdis hwt _).trans (ht q)

theorem normalizedFive_core_for (P : (Fin 50 → K) → Prop) (hP : ∀ x, P x → Good cuspData5 x)
    (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (D : ∀ q : Class K, CoverFive q)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (hW₀ : W ∈ 𝓝 (1 : PfaffianWeilBeta.Arch K)) (H : ℝ) (hH : 0 < H) :
    let S := bodyCoreFive D
    ∃ (F : Class K → Set (PfaffianWeilBeta.Arch K))
      (C B : ℝ), 0 ≤ C ∧ 0 ≤ B ∧ (∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) ∧
      (∀ Z ε q, IsCompact (S Z ε q)) ∧
      (∀ M w Z ε : ℝ, 0 < Z → |w| ≤ M * Z^((50:ℝ)/60) →
        |(∑ q, gauge K (F q)).toReal*w - (∑ q, (gauge K (F q ∩ S Z ε q)).toReal)*w| ≤
          M*B*Z^(((50:ℝ)-ε)/60)) ∧
      ∀ {I : Type} [Fintype I]
        (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K)
        (_hu : ∀ i, u i • r i = embed (x i))
        (_hd : ∀ i, pfaffianDiscriminant (x i) ≠ 0)
        (_hl : ∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v))
        (_hx : ∀ i, (OrbitFive P) (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
        [_hsx : ∀ i, Finite (stabilizer (GroupFive K) (x i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)),
        let A := (bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i)))
          (multiplicityFive x r W)).toReal / (gauge K W).toReal
        let M := ∑ i, (Nat.card (stabilizer (GroupFive K) (x i)):ℝ)⁻¹
        0 ≤ M - A ∧ M - A ≤ C * Z^(((50:ℝ)-ε)/60) := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hW₀).ne'
  have hfin := hw.measure_lt_top (μ:=gauge K)
  have h (q : Class K) := exact_tailFive_for P hP hW (D q).B (D q).hu W hw H hH q (D q).δ (D q).cover_all
  choose F hF hm hdom C hC ht using h
  let S := bodyCoreFive D
  have hk (Z ε : ℝ) (q : Class K) : IsCompact (S Z ε q) :=
    compact_core (D q).B _ (spacing_pos 5 (by decide)) _
  obtain ⟨B,hB,hvol⟩ := restoreFive hW D F hdom hF
  let C' := ∑ q, C q
  have hC' : 0 ≤ C' := Finset.sum_nonneg (fun q _ => hC q)
  refine ⟨F,C'/(gauge K W).toReal,B,div_nonneg hC' ENNReal.toReal_nonneg,hB,hdom,hk,?_,?_⟩
  · exact fun M w Z ε hZ hw' => hvol M w Z ε hZ hw'
  intro I _ x r u hu hd hl hx hdis hst hsx Z ε hZ he hr
  have h₁ := familyFive_for P hW hInv F (S Z ε) hdom (fun q => (hk Z ε q).isClosed.measurableSet)
    W hw.isClosed.measurableSet x r u hu hd hl hx hdis H Z ε hZ hr C hC
    (fun q => (ht q Z ε hZ he).2)
  dsimp only at h₁
  rw [gauge_inv hW] at h₁
  have hb (i : I) : 0 < Nat.card (stabilizer (GroupFive K) (x i)) := by
    exact Nat.card_pos
  rw [div_mul_eq_mul_div]
  exact normalized_count _ _ hV hfin.ne _ hb _ (mul_nonneg hC'
    (Real.rpow_nonneg (zero_le_one.trans hZ) _)) h₁.1 h₁.2

end SelmerRank.HigherSiegel
