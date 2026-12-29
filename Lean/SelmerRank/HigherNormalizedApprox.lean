import SelmerRank.HigherVolumeSum
import SelmerRank.HigherArchInverse
import SelmerRank.HigherSignedComparison

/-! The real, normalized estimate for a finite set of rational orbits
with a window of positive volume. Inversion invariance is used only to
identify the two window volumes. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal Pointwise Topology
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible QuarticPoint
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K]

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

def bodyCoreFour (D : ∀ q : Class K, CoverFour q) (Z ε : ℝ) (q : Class K) :=
  core (D q).B (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i))
    (spacing K 4) (ε*(Real.log Z/24))

theorem normalizedFour_core (hW : WeilPGL2Input K) [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFour q)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (hW₀ : W ∈ 𝓝 (1 : QuadricWeilBeta.Arch K)) (H : ℝ) (hH : 0 < H) :
    let S := bodyCoreFour D
    ∃ (F : Class K → Set (QuadricWeilBeta.Arch K))
      (C B : ℝ), 0 ≤ C ∧ 0 ≤ B ∧ (∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) ∧
      (∀ Z ε q, IsCompact (S Z ε q)) ∧
      (∀ M w Z ε : ℝ, 0 < Z → |w| ≤ M * Z^((20:ℝ)/24) →
        |(∑ q, gauge K (F q)).toReal*w - (∑ q, (gauge K (F q ∩ S Z ε q)).toReal)*w| ≤
          M*B*Z^(((20:ℝ)-ε)/24)) ∧
      ∀ {I : Type} [Fintype I]
        (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K)
        (_hu : ∀ i, u i • r i = embed (x i))
        (_hd : ∀ i, quadricDiscriminant (x i) ≠ 0)
        (_hl : ∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v))
        (_hx : ∀ i, exactFour (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)),
        let A := (bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i)))
          (multiplicityFour x r W)).toReal / (gauge K W).toReal
        let M := ∑ i, (Nat.card (stabilizer (GroupFour K) (x i)):ℝ)⁻¹
        0 ≤ M - A ∧ M - A ≤ C * Z^(((20:ℝ)-ε)/24) := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hW₀).ne'
  have hfin := hw.measure_lt_top (μ:=gauge K)
  have h (q : Class K) := exact_tailFour hW (D q).B (D q).hu W hw H hH q (D q).δ (D q).cover_all
  choose F hF hm hdom C hC ht using h
  let S := bodyCoreFour D
  have hk (Z ε : ℝ) (q : Class K) : IsCompact (S Z ε q) :=
    compact_core (D q).B _ (spacing_pos 4 (by decide)) _
  obtain ⟨B,hB,hvol⟩ := restoreFour hW D F hdom hF
  let C' := ∑ q, C q
  have hC' : 0 ≤ C' := Finset.sum_nonneg (fun q _ => hC q)
  refine ⟨F,C'/(gauge K W).toReal,B,div_nonneg hC' ENNReal.toReal_nonneg,hB,hdom,hk,?_,?_⟩
  · exact fun M w Z ε hZ hw' => hvol M w Z ε hZ hw'
  intro I _ x r u hu hd hl hx hdis hst Z ε hZ he hr
  have h₁ := familyFour hW F (S Z ε) hdom (fun q => (hk Z ε q).isClosed.measurableSet)
    W hw.isClosed.measurableSet x r u hu hd hl hx hdis H Z ε hZ hr C hC
    (fun q => (ht q Z ε hZ he).2)
  dsimp only at h₁
  rw [gauge_inv hW] at h₁
  have hb (i : I) : 0 < Nat.card (stabilizer (GroupFour K) (x i)) := by
    let := (stabilizer_bound (x i) (hd i)).1
    exact Nat.card_pos
  rw [div_mul_eq_mul_div]
  exact normalized_count _ _ hV hfin.ne _ hb _ (mul_nonneg hC'
    (Real.rpow_nonneg (zero_le_one.trans hZ) _)) h₁.1 h₁.2

theorem normalizedFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFour q)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (hW₀ : W ∈ 𝓝 (1 : QuadricWeilBeta.Arch K)) (H : ℝ) (hH : 0 < H) :
    ∃ (F : Class K → Set (QuadricWeilBeta.Arch K)) (S : ℝ → ℝ → Class K → Set (QuadricWeilBeta.Arch K))
      (C B : ℝ), 0 ≤ C ∧ 0 ≤ B ∧ (∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) ∧
      (∀ Z ε q, IsCompact (S Z ε q)) ∧
      (∀ M w Z ε : ℝ, 0 < Z → |w| ≤ M * Z^((20:ℝ)/24) →
        |(∑ q, gauge K (F q)).toReal*w - (∑ q, (gauge K (F q ∩ S Z ε q)).toReal)*w| ≤
          M*B*Z^(((20:ℝ)-ε)/24)) ∧
      ∀ {I : Type} [Fintype I]
        (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K)
        (_hu : ∀ i, u i • r i = embed (x i))
        (_hd : ∀ i, quadricDiscriminant (x i) ≠ 0)
        (_hl : ∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v))
        (_hx : ∀ i, exactFour (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)),
        let A := (bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i)))
          (multiplicityFour x r W)).toReal / (gauge K W).toReal
        let M := ∑ i, (Nat.card (stabilizer (GroupFour K) (x i)):ℝ)⁻¹
        0 ≤ M - A ∧ M - A ≤ C * Z^(((20:ℝ)-ε)/24) := by
  obtain ⟨F,C,B,h⟩ := normalizedFour_core hW D W hw hW₀ H hH
  exact ⟨F,bodyCoreFour D,C,B,h⟩

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

def bodyCoreFive (D : ∀ q : Class K, CoverFive q) (Z ε : ℝ) (q : Class K) :=
  core (D q).B (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i))
    (spacing K 5) (ε*(Real.log Z/60))

theorem normalizedFive_core (hW : WeilPGL2Input K) [Fintype (Class K)]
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
        (_hx : ∀ i, exactFive (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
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
  have h (q : Class K) := exact_tailFive hW (D q).B (D q).hu W hw H hH q (D q).δ (D q).cover_all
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
  have h₁ := familyFive hW hInv F (S Z ε) hdom (fun q => (hk Z ε q).isClosed.measurableSet)
    W hw.isClosed.measurableSet x r u hu hd hl hx hdis H Z ε hZ hr C hC
    (fun q => (ht q Z ε hZ he).2)
  dsimp only at h₁
  rw [gauge_inv hW] at h₁
  have hb (i : I) : 0 < Nat.card (stabilizer (GroupFive K) (x i)) := by
    exact Nat.card_pos
  rw [div_mul_eq_mul_div]
  exact normalized_count _ _ hV hfin.ne _ hb _ (mul_nonneg hC'
    (Real.rpow_nonneg (zero_le_one.trans hZ) _)) h₁.1 h₁.2

theorem normalizedFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (D : ∀ q : Class K, CoverFive q)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (hW₀ : W ∈ 𝓝 (1 : PfaffianWeilBeta.Arch K)) (H : ℝ) (hH : 0 < H) :
    ∃ (F : Class K → Set (PfaffianWeilBeta.Arch K)) (S : ℝ → ℝ → Class K → Set (PfaffianWeilBeta.Arch K))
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
        (_hx : ∀ i, exactFive (x i)) (_hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
        [_hst : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
        [_hsx : ∀ i, Finite (stabilizer (GroupFive K) (x i))]
        (Z ε : ℝ) (_hZ : 1 ≤ Z) (_he : ε ≤ 1/10) (_hr : ∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)),
        let A := (bodyMass (gauge K) F (S Z ε) (fun i => ENNReal.ofReal (localWeight (x i)))
          (multiplicityFive x r W)).toReal / (gauge K W).toReal
        let M := ∑ i, (Nat.card (stabilizer (GroupFive K) (x i)):ℝ)⁻¹
        0 ≤ M - A ∧ M - A ≤ C * Z^(((50:ℝ)-ε)/60) := by
  obtain ⟨F,C,B,h⟩ := normalizedFive_core hW hInv D W hw hW₀ H hH
  exact ⟨F,bodyCoreFive D,C,B,h⟩

end Five

end SelmerRank.HigherSiegel

