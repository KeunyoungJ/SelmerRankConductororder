import SelmerRank.HigherWindowRational

/-! The actual beta lattice on the part of a fundamental domain
outside the compact truncation of a finite Siegel cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField Set MeasureTheory WeierstrassCurve
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

theorem beta_tailFour (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : QuadricWeilBeta.Class K) (P : (Fin 20 → K) → Prop)
    (δ : I → QuadricWeilGroup.GroupFour K)
    (hP : ∀ i x, P x → Good cuspData4 ((δ i)⁻¹ • x)) :
    let D := fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) (δ i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B D, ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in F \ core B D (spacing K 4) (ε*(Real.log Z/24)),
        tally actFour (pointsFour q P) W H (Real.log Z/24) g ∂QuadricWeilBeta.gauge K) ≤
        ENNReal.ofReal (C * Z^(((20:ℝ)-ε)/24)) := by
  let := QuadricWeilBeta.gauge_haar hW
  exact translated_tail actFour mulFour cuspData4 (pointsFour q P) W H hH B 4 24
    _ (fun i => translateFour q P (δ i) (hP i)) (QuadricWeilBeta.gauge K)
    (tailFour hW B hu W hw)

theorem beta_tailFive (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : PfaffianWeilBeta.Class K) (P : (Fin 50 → K) → Prop)
    (δ : I → PfaffianWeilGroup.GroupFive K)
    (hP : ∀ i x, P x → Good cuspData5 ((δ i)⁻¹ • x)) :
    let D := fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) (δ i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B D, ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in F \ core B D (spacing K 5) (ε*(Real.log Z/60)),
        tally actFive (pointsFive q P) W H (Real.log Z/60) g ∂PfaffianWeilBeta.gauge K) ≤
        ENNReal.ofReal (C * Z^(((50:ℝ)-ε)/60)) := by
  let := PfaffianWeilBeta.gauge_haar hW
  exact translated_tail actFive mulFive cuspData5 (pointsFive q P) W H hH B 5 60
    _ (fun i => translateFive q P (δ i) (hP i)) (PfaffianWeilBeta.gauge K)
    (tailFive hW B hu W hw)

def WitnessFour (x : Fin 20 → K) : Prop :=
  quadricDiscriminant x ≠ 0 ∧ ∃ (W : WeierstrassCurve K) (c : TorsionCocycle W 4),
    2 • cocycleClass c ≠ 0 ∧ ∃ e : GeometricTorsion W 2 ≃
      ((quadricResolventQuartic (quadricCoordinates x).1 (quadricCoordinates x).2).map
        (algebraMap K (AlgebraicClosure K))).projectiveRoots,
    ∀ σ P, (e (cocycleAction (cocycleTwoOfFour c) σ P)).val = projectiveLineGaloisMap σ (e P).val

def WitnessFive (x : Fin 50 → K) : Prop :=
  let A := pfaffianCoordinateModel x
  let A' := A.map (algebraMap K (AlgebraicClosure K))
  PfaffianFiniteHyperplaneIntersections A' ∧ PfaffianTangentRegular A' ∧ PfaffianInfiniteCurve A' ∧
    ∃ D : PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ,
      (∀ q ∈ D.support, q ∈ projectiveImage (F:=AlgebraicClosure K)
        {t | pfaffianCurvePoint A' t ∧ t 4 = 0}) ∧
      D.sum (fun _ n => n) = 5 ∧
      ∃ (C : Type) (classOf : (PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ) → C)
        (W : WeierstrassCurve K) (c : TorsionCocycle W 5), cocycleClass c ≠ 0 ∧
        ∃ e : GeometricTorsion W 5 ≃ PfaffianFlexSet A classOf D,
          ∀ σ P, (e (cocycleAction c σ P)).val = pfaffianGaloisProjectiveMap σ (e P).val

theorem witness_four (x : Fin 20 → K) (h : WitnessFour x) : Good cuspData4 x := by
  obtain ⟨hd,W,c,hc,e,he⟩ := h
  exact good_four x (quadric_exactOrder_downset_avoids x hd W c hc e he)

theorem witness_five (x : Fin 50 → K) (h : WitnessFive x) : Good cuspData5 x := by
  obtain ⟨hf,hs,hi,D,hD,hdeg,C,c,W,z,hz,e,he⟩ := h
  exact good_five x (pfaffian_exactOrder_avoids_patterns _ hf hs hi D hD hdeg c W z hz e he)

def exactFour (x : Fin 20 → K) := ∀ g : QuadricWeilGroup.GroupFour K, WitnessFour (g • x)
def exactFive (x : Fin 50 → K) := ∀ g : PfaffianWeilGroup.GroupFive K, WitnessFive (g • x)

theorem exactFour_smul (g : QuadricWeilGroup.GroupFour K) (x : Fin 20 → K) :
    exactFour (g • x) ↔ exactFour x := by
  constructor
  · intro h k
    simpa [mul_smul] using h (k*g⁻¹)
  · intro h k
    exact (mul_smul k g x) ▸ h (k*g)

theorem exactFive_smul (g : PfaffianWeilGroup.GroupFive K) (x : Fin 50 → K) :
    exactFive (g • x) ↔ exactFive x := by
  constructor
  · intro h k
    simpa [mul_smul] using h (k*g⁻¹)
  · intro h k
    exact (mul_smul k g x) ▸ h (k*g)


theorem exact_tailFour (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : QuadricWeilBeta.Class K) (δ : I → QuadricWeilGroup.GroupFour K)
    (hcov : ∀ g : QuadricWeilBeta.Arch K, ∃ γ : QuadricWeilBeta.gamma (QuadricWeilBeta.beta q),
      (γ : QuadricWeilBeta.Arch K) * g ∈ cover B (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) (δ i))) :
    let D := fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) (δ i)
    ∃ F : Set (QuadricWeilBeta.Arch K), F ⊆ cover B D ∧ MeasurableSet F ∧
      IsFundamentalDomain (QuadricWeilBeta.gamma (QuadricWeilBeta.beta q)) F (QuadricWeilBeta.gauge K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
        let S := core B D (spacing K 4) (ε*(Real.log Z/24))
        IsCompact S ∧ (∫⁻ g in F \ S, tally actFour (pointsFour q exactFour) W H
          (Real.log Z/24) g ∂QuadricWeilBeta.gauge K) ≤ ENNReal.ofReal (C * Z^(((20:ℝ)-ε)/24)) := by
  let := QuadricWeilBeta.gauge_haar hW
  let := QuadricWeilBeta.gamma_discrete (QuadricWeilBeta.beta q)
  let : Countable (QuadricWeilBeta.gamma (QuadricWeilBeta.beta q)) :=
    countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  obtain ⟨F,hF,hMeas,hdom⟩ := domain B _ (QuadricWeilBeta.gauge K) _ hcov
  obtain ⟨C,hC,h⟩ := beta_tailFour hW B hu W hw H hH q exactFour δ
    (fun i x hx => witness_four _ (hx (δ i)⁻¹))
  exact ⟨F,hF,hMeas,hdom,C,hC,fun Z ε hZ he =>
    ⟨compact_core B _ (spacing_pos 4 (by decide)) _,h F hF Z ε hZ he⟩⟩

theorem exact_tailFive (hW : WeilPGL2Input K)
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
        IsCompact S ∧ (∫⁻ g in F \ S, tally actFive (pointsFive q exactFive) W H
          (Real.log Z/60) g ∂PfaffianWeilBeta.gauge K) ≤ ENNReal.ofReal (C * Z^(((50:ℝ)-ε)/60)) := by
  let := PfaffianWeilBeta.gauge_haar hW
  let := PfaffianWeilBeta.gamma_discrete (PfaffianWeilBeta.beta q)
  let : Countable (PfaffianWeilBeta.gamma (PfaffianWeilBeta.beta q)) :=
    countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  obtain ⟨F,hF,hMeas,hdom⟩ := domain B _ (PfaffianWeilBeta.gauge K) _ hcov
  obtain ⟨C,hC,h⟩ := beta_tailFive hW B hu W hw H hH q exactFive δ
    (fun i x hx => witness_five _ (hx (δ i)⁻¹))
  exact ⟨F,hF,hMeas,hdom,C,hC,fun Z ε hZ he =>
    ⟨compact_core B _ (spacing_pos 5 (by decide)) _,h F hF Z ε hZ he⟩⟩

end SelmerRank.HigherSiegel
