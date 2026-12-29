import SelmerRank.HigherWindowDomain
import SelmerRank.QuarticAdjointIntegralGroup
import SelmerRank.CubicWeilArrow
import SelmerRank.HigherContragradient

/-! Move the standard integral cover to each finite adelic twist.
The rational change uses right coset representatives before taking
the inverse in the twisted lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField Pointwise MatrixGroups
namespace SelmerRank.HigherSiegel

theorem higher_beta_cover {G A L : Type} [Group G] [Group A] [Group L]
    [TopologicalSpace A] [TopologicalSpace L] [IsTopologicalGroup L] {r : ℕ}
    {t : (Fin r → ℕ) → A} (B : BandData A t) (δ : G →* A × L) (U : Subgroup L)
    (hc : IsCompact (U : Set L)) (ho : IsOpen (U : Set L)) (D : Finset G)
    (h : ∀ x : A, ∃ γ, WeilBeta.finite δ γ ∈ U ∧ ∃ d ∈ D, ∃ i, ∃ z ∈ band B i,
      x = WeilBeta.arch δ γ * (WeilBeta.arch δ d * z)) (b : L) :
    ∃ T : Finset G, ∀ x : A, ∃ γ : WeilBeta.lattice δ U b,
      γ.val*x ∈ cover B (fun d : T => WeilBeta.arch δ d.val) := by
  obtain ⟨E,hE⟩ := compact_open_beta_cosets (WeilBeta.finite δ) U hc ho 1 b
  refine ⟨E*D,fun x => ?_⟩
  obtain ⟨γ,hγ,d,hd,i,z,hz,hx⟩ := h x
  obtain ⟨e,he,h⟩ := hE γ (by
    change 1 * WeilBeta.finite δ γ * (1:L)⁻¹ ∈ U
    simpa using hγ)
  let g := (γ*e⁻¹)⁻¹
  have hg : g ∈ WeilBeta.rational δ U b := (WeilBeta.rational δ U b).inv_mem h
  refine ⟨⟨_,⟨g,hg,rfl⟩⟩,Set.mem_iUnion.mpr ⟨⟨e*d,Finset.mul_mem_mul he hd⟩,
    Set.mem_iUnion.mpr ⟨i,⟨z,hz,?_⟩⟩⟩⟩
  change WeilBeta.arch δ (e*d) * z = WeilBeta.arch δ g * x
  rw [hx,←mul_assoc,←map_mul,show g*γ=e by unfold g; group,map_mul,mul_assoc]

theorem dual_arrow {K : Type} [Field K] [NumberField K] {m : ℕ} (g : GL (Fin m) K)
    (h : CubicWeilFinite.Arrow 1 1 g) : CubicWeilFinite.Arrow 1 1 (dualGL m g) := by
  refine ⟨fun i j => ?_,fun i j => ?_⟩
  · exact h.2 j i
  · rw [←map_inv]
    exact h.1 j i

open CubicWeilFinite
theorem arrow_standard_local {K : Type} [Field K] [NumberField K] {m : ℕ}
    (g : GL (Fin m) K) (h : Arrow 1 1 g) (v : FinitePrime K) :
    GeneralLinearGroup.map (algebraMap K (LocalField v)) g ∈ PfaffianWeilLocal.ordinary v m := by
  have hf : Frame (1 : Ideals m K) (1 : Data m K) := by
    refine ⟨fun w i => ?_,Filter.Eventually.of_forall fun _ => rfl⟩
    simp [FractionalIdeal.count_one]
  have hg := (arrow_iff_relative hf hf).mp h v
  rw [relative,show (1 : Data m K) v = fun _ => 1 from rfl,CubicWeilFinite.diag_one,inv_one,one_mul,mul_one] at hg
  exact (PfaffianWeilLocal.mem_ordinary v _).mpr hg

variable {K : Type} [Field K] [NumberField K]

theorem standard_four_finite (g : QuadricWeilGroup.Kernel K)
    (h₁ : Arrow 1 1 g.val.1) (h₂ : Arrow 1 1 g.val.2) :
    WeilBeta.finite (QuadricWeilAdeles.δGroup K) (QuadricWeilGroup.project g)
      ∈ QuadricWeilAdeles.quotientU K := by
  intro v
  exact ⟨QuadricWeilGroup.liftKernel (algebraMap K (LocalField v)) g,
    ⟨arrow_standard_local _ h₁ v,arrow_standard_local _ h₂ v⟩,rfl⟩

theorem standard_five_finite (g : PfaffianWeilGroup.Kernel K)
    (h₁ : Arrow 1 1 g.val.1) (h₂ : Arrow 1 1 g.val.2) :
    WeilBeta.finite (PfaffianWeilAdeles.δGroup K) (PfaffianWeilGroup.project g)
      ∈ PfaffianWeilAdeles.quotientU K := by
  intro v
  exact ⟨PfaffianWeilGroup.liftKernel (algebraMap K (LocalField v)) g,
    ⟨arrow_standard_local _ h₁ v,arrow_standard_local _ h₂ v⟩,rfl⟩

end SelmerRank.HigherSiegel
