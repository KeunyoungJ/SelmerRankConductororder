import SelmerRank.HigherArchLayerMass

/-! Use a single real-exponential graph over all contents and both
versions of each shell, including labels that do not occur on the lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e d k : ℕ} {T J : Type}

abbrev WindowParam (K : Type) [Field K] [NumberField K] (d k : ℕ)
    (G : Type) := ClassGroup (𝓞 K) × ℝ × ℝ × G × Option (Labels K d k)

def cutDomain (a : IntegralContent K) (Z : ℝ) (f : Labels K d k → ArchPair K → ℝ)
    (l : Option (Labels K d k)) : Set (ArchPair K) :=
  l.elim {p | quarticShellSlice a Z p} (fun l => {p | quarticShellSlice a Z p ∧ f l p = 1})

theorem cut_domain_region (a : T → IntegralContent K) (Z : T → ℝ)
    (f : T → Labels K d k → ArchPair K → ℝ)
    (h : UniformRegion (fun z : T × Labels K d k =>
      {p | quarticShellSlice (a z.1) (Z z.1) p ∧ f z.1 z.2 p = 1})) :
    UniformRegion (fun z : T × Option (Labels K d k) => cutDomain (a z.1) (Z z.1) (f z.1) z.2) :=
  uniform_cuts _ (fun t l => {p | quarticShellSlice (a t) (Z t) p ∧ f t l p = 1}) (shell_region a Z) h

theorem cut_domain_regular (a : IntegralContent K) (Z : ℝ)
    (f : Labels K d k → ArchPair K → ℝ) (l : Option (Labels K d k)) :
    ∀ p ∈ cutDomain a Z f l, archRegular p := by
  cases l
  · exact fun _ h => h.1.1
  · exact fun _ h => h.1.1.1

variable {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D) (b : ℕ)
    (hC : LocalConductorInput K) (c : ℕ)
    (a : T → IntegralContent K) (X Z : T → ℝ)

theorem unit_domain :
    UniformRegion (fun z : T × Option (Labels K (n+1) c) =>
      cutDomain (a z.1) (Z z.1) (conductorTest I b (a z.1) hC c (X z.1)) z.2) := by
  refine cut_domain_region a Z (fun t => conductorTest I b (a t) hC c (X t)) ?_
  have h := unit_region (fun z : T × Labels K (n+1) c => a z.1)
    (fun z => X z.1) (fun z => Z z.1) I b hC c Prod.snd
  obtain ⟨m,q,F,hF,hp⟩ := h
  refine ⟨m,q,F,hF,fun z => ?_⟩
  obtain ⟨u,hu⟩ := hp z
  have he := fun p => unit_set_iff (fun z => a z.1) (fun z => X z.1) (fun z => Z z.1) I b hC c Prod.snd z p
  exact ⟨u,(Set.ext (fun p => (he p).symm)).trans hu⟩

theorem cell_domain (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    UniformRegion (fun z : T × Option (Labels K (n+1) c) =>
      cutDomain (a z.1) (Z z.1) (cellTest I b R H Γ i (a z.1) c (X z.1)) z.2) := by
  refine cut_domain_region a Z (fun t => cellTest I b R H Γ i (a t) c (X t)) ?_
  have h := cell_region (fun z : T × Labels K (n+1) c => a z.1)
    (fun z => X z.1) (fun z => Z z.1) I b hC c Prod.snd R H Γ i
  obtain ⟨m,q,F,hF,hp⟩ := h
  refine ⟨m,q,F,hF,fun z => ?_⟩
  obtain ⟨u,hu⟩ := hp z
  have he := fun p => cell_set_iff (fun z => a z.1) (fun z => X z.1) (fun z => Z z.1) I b hC c Prod.snd R H Γ i z p
  exact ⟨u,(Set.ext (fun p => (he p).symm)).trans hu⟩


theorem unit_domain_volume (A : IntegralContent K) (x z : ℝ) (l : Labels K (n+1) c) :
    volume (cutDomain A z (conductorTest I b A hC c x) (some l)) =
      unitVolume I b A hC c x z l := by
  apply congrArg volume
  ext p
  exact (unit_set_iff (T:=Unit) (fun _ => A) (fun _ => x) (fun _ => z)
    I b hC c (fun _ => l) () p).symm

theorem cell_domain_volume (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (A : IntegralContent K) (x z : ℝ) (hz : 0 < z) (l : Labels K (n+1) c) :
    volume (cutDomain A z (cellTest I b R H Γ i A c x) (some l)) =
      cellVolume I b A hC c x z R H Γ i l := by
  refine Eq.trans ?_ (cell_set_volume (T:=Unit) (fun _ => A) (fun _ => x) (fun _ => z)
    I b hC c (fun _ => l) R H Γ i () hz)
  apply congrArg volume
  ext p
  exact (cell_set_iff (T:=Unit) (fun _ => A) (fun _ => x) (fun _ => z)
    I b hC c (fun _ => l) R H Γ i () p).symm

end SelmerRank.HigherRecord
