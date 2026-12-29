import SelmerRank.HigherSiegelRoots

/-! Siegel bands on the actual archimedean groups with their raw gauges.
The hypotheses on the compact factors are stated separately from the
lattice count and the existence of a covering. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Pointwise ENNReal BigOperators
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K]

structure BandData (G : Type) [Group G] [TopologicalSpace G] {r : ℕ} (t : (Fin r → ℕ) → G) where
  P : Subgroup G
  C : Subgroup G
  Ω : Set G
  M : Set G
  sub : Ω ⊆ P
  compact : IsCompact Ω
  compactC : IsCompact (C : Set G)
  compactM : IsCompact M
  torus : ∀ i, t i ∈ P
  commutes : ∀ i g, g ∈ P → g ∈ C → Commute (t i) g
  bounded : ∀ i g, g ∈ Ω → (t i)⁻¹ * g * t i ∈ M

def band {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} {t : (Fin r → ℕ) → G}
    (B : BandData G t) (i : Fin r → ℕ) :=
  siegelBand B.Ω (t i) B.C

theorem quadric_bands (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) splitFour)
    (hu : ∀ x, unipotent fourProj rootsFour x ∈ B.P) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ u, QuadricWeilBeta.gauge K (band B u) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog cuspData4 4 (radii (spacing K 4) u))) := by
  let := QuadricWeilBeta.gauge_haar hW
  exact arch_bands 4 (by decide) (by decide) fourProj rootsFour (QuadricWeilBeta.gauge K)
    cuspData4 (by decide) firstFour secondFour (fun u j => 4 * rowFour u j)
    firstFour_root secondFour_root sumFour (fun j hj i => cuspTorus4.2.2.2.1 j hj i.val (Finset.mem_range.mpr i.isLt))
    B.P B.C B.Ω B.M B.sub B.compact B.compactC B.compactM B.torus B.commutes B.bounded hu

theorem pfaffian_bands (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) splitFive)
    (hu : ∀ x, unipotent fiveProj rootsFive x ∈ B.P) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ u, PfaffianWeilBeta.gauge K (band B u) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog cuspData5 5 (radii (spacing K 5) u))) := by
  let := PfaffianWeilBeta.gauge_haar hW
  exact arch_bands 5 (by decide) (by decide) fiveProj rootsFive (PfaffianWeilBeta.gauge K)
    cuspData5 (by decide) firstFive secondFive (fun u j => 5 * rowFive u j)
    firstFive_root secondFive_root sumFive (fun j hj i => cuspTorus5.2.2.2.1 j hj i.val (Finset.mem_range.mpr i.isLt))
    B.P B.C B.Ω B.M B.sub B.compact B.compactC B.compactM B.torus B.commutes B.bounded hu

end SelmerRank.HigherSiegel
