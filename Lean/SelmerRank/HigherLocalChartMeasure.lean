import SelmerRank.LocalPolynomialLift
import SelmerRank.QuarticLocalUPartition
import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.LocalVectorResidue

/-! Congruence cells at positive depths generate the Borel sets of the
maximal-ideal chart in arbitrary finite dimension. Agreement on these
cells determines the pullback of the actual group measure. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4200
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.HigherLocalChartMeasure
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (m : ℕ)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v

abbrev axis : Set (Fin m → O) := localVectorResidueField v m ⁻¹' {0}

theorem axis_clopen : IsClopen (axis v m) :=
  quarticPreimage_isClopen_of_open_fibers (localVectorResidueField_fiber_open v m) _

def fiber (n : ℕ) (x : axis v m) : Set (axis v m) :=
  {t | localVectorResidue v m n t.val = localVectorResidue v m n x.val}

theorem fiber_one (x : axis v m) : fiber v m 1 x = univ := by
  apply Set.eq_univ_of_forall
  intro y
  exact funext fun i => Ideal.Quotient.eq.mpr (by
    rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff, map_sub,sub_eq_zero]
    have hy : localVectorResidueField v m y.val = 0 := y.property
    have hx : localVectorResidueField v m x.val = 0 := x.property
    exact congrFun (hy.trans hx.symm) i)

theorem fiber_clopen (n : ℕ) (x : axis v m) : IsClopen (fiber v m n x) := by
  have hl : IsLocallyConstant (localVectorResidue v m n) := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro b
    have he : localVectorResidue v m n ⁻¹' {b} = Set.pi univ
        (fun i => Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {b i}) := by
      ext z
      simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
      exact funext_iff
    rw [he]
    exact isOpen_set_pi finite_univ (fun i _ => localResidue_fiber_open v n (b i))
  exact (hl.isClopen_fiber (localVectorResidue v m n x.val)).preimage continuous_subtype_val

theorem fiber_mono (x : axis v m) : Antitone (fun n => fiber v m n x) := by
  intro n k h y hy
  exact funext fun i =>
    Ideal.Quotient.eq.mpr (localResidueIdeal_mono v h (Ideal.Quotient.eq.mp (congrFun hy i)))

theorem iInter_fiber (x : axis v m) : (⋂ n : ℕ, fiber v m (n+1) x) = {x} := by
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    exact Subtype.ext (funext fun i => sub_eq_zero.mp
      (localResidueIdeal_separated v (y.val i - x.val i) fun n =>
        Ideal.Quotient.eq.mp (congrFun (mem_iInter.mp hy n) i)))
  · rintro rfl
    exact mem_iInter.mpr (fun _ => rfl)

def cells : Set (Set (axis v m)) := {s | ∃ (n : ℕ) (x : axis v m), s = fiber v m (n+1) x}

theorem cells_piSystem : IsPiSystem (cells v m) := by
  rintro _ ⟨i,x,rfl⟩ _ ⟨j,y,rfl⟩ ⟨z,hzx,hzy⟩
  have he (n : ℕ) (a : axis v m) (h : z ∈ fiber v m n a) : fiber v m n a = fiber v m n z := by
    change localVectorResidue v m n z.val = localVectorResidue v m n a.val at h
    unfold fiber
    rw [h]
  rw [he _ _ hzx,he _ _ hzy]
  rcases le_total i j with hij|hji
  · exact ⟨j,z,inter_eq_right.mpr (fiber_mono v m z (Nat.succ_le_succ hij))⟩
  · exact ⟨i,z,inter_eq_left.mpr (fiber_mono v m z (Nat.succ_le_succ hji))⟩

theorem cells_basis : TopologicalSpace.IsTopologicalBasis (cells v m) := by
  let : CompactSpace (axis v m) := isCompact_iff_compactSpace.mp (axis_clopen v m).isClosed.isCompact
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s:=cells v m)
  · rintro _ ⟨n,x,rfl⟩
    exact (fiber_clopen v m _ x).isOpen
  intro x s hx hs
  obtain ⟨n,hd⟩ := hs.isClosed_compl.isCompact.elim_directed_family_closed
    (fun n : ℕ => fiber v m (n+1) x) (fun _ => (fiber_clopen v m _ x).isClosed)
    (by rw [iInter_fiber]; exact disjoint_singleton_right.mpr (not_not.mpr hx))
    (fun i j => ⟨max i j,fiber_mono v m x (Nat.succ_le_succ (le_max_left _ _)),
      fiber_mono v m x (Nat.succ_le_succ (le_max_right _ _))⟩)
  refine ⟨_,⟨n,x,rfl⟩,rfl,?_⟩
  intro y hy
  by_contra h
  exact Set.disjoint_left.mp hd h hy

theorem cells_univ : univ ∈ cells v m := by
  let x : axis v m := ⟨0,funext fun _ => map_zero _⟩
  exact ⟨0,x,(fiber_one v m x).symm⟩

theorem measure_eq {μ ν : Measure (axis v m)} (hμ : μ univ ≠ ∞)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ x : axis v m, μ (fiber v m n x) = ν (fiber v m n x)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (cells v m) (fun _ => Set.univ)
    (BorelSpace.measurable_eq.trans (cells_basis v m).borel_eq_generateFrom)
    (cells_piSystem v m) (Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨0,trivial⟩)
    (fun _ => cells_univ v m) (fun _ => hμ) ?_
  rintro _ ⟨n,x,rfl⟩
  exact h (n+1) (Nat.succ_pos _) x

variable {G : Type} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem chart_comap (μ : Measure G) (f : axis v m → G) (hf : Continuous f)
    (hi : Function.Injective f) (g : axis v m → Fin m → F) (hg : Continuous g)
    (hj : Function.Injective g)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ x : axis v m,
      μ (f '' fiber v m n x) = localFieldVectorHaar v m (g '' fiber v m n x)) :
    μ.comap f = (localFieldVectorHaar v m).comap g := by
  let : CompactSpace (axis v m) := isCompact_iff_compactSpace.mp (axis_clopen v m).isClosed.isCompact
  have hfe := (hf.isClosedEmbedding hi).measurableEmbedding
  have hge := (hg.isClosedEmbedding hj).measurableEmbedding
  symm
  apply measure_eq v m
  · rw [hge.comap_apply]
    exact (isCompact_univ.image hg).measure_lt_top.ne
  intro n hn x
  rw [hfe.comap_apply,hge.comap_apply,h n hn x]

end SelmerRank.HigherLocalChartMeasure
