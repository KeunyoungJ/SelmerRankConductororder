import SelmerRank.PfaffianWeilLocal
import SelmerRank.WeilRestricted

/-! The adelic groups and their rational diagonal maps. The archimedean
part is first, and the finite part uses the full integral compact open. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open Matrix NumberField Filter Set
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.PfaffianWeilAdeles
open PfaffianWeilGroup PfaffianWeilLocal WeilRestricted

variable (K : Type) [Field K] [NumberField K]

abbrev OrdinaryF (m : ℕ) := Space (fun v : FinitePrime K => ordinary v m)
abbrev TorusF := Space (fun v : FinitePrime K => unit v)
abbrev PairF := Space (fun v : FinitePrime K => pair v)
abbrev KernelF := Space (fun v : FinitePrime K => kerU v)
abbrev GroupF := Space (fun v : FinitePrime K => groupU v)

abbrev Ordinary (m : ℕ) := (∀ v : InfinitePlace K, GL (Fin m) v.Completion) × OrdinaryF K m
abbrev Torus := (∀ v : InfinitePlace K, v.Completionˣ) × TorusF K
abbrev Pair := (∀ v : InfinitePlace K, PairGL v.Completion) × PairF K
abbrev Ker := (∀ v : InfinitePlace K, Kernel v.Completion) × KernelF K
abbrev Group := (∀ v : InfinitePlace K, GroupFive v.Completion) × GroupF K

def δOrdinary (m : ℕ) : GL (Fin m) K →* Ordinary K m :=
  (MonoidHom.pi fun v : InfinitePlace K => GeneralLinearGroup.map (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => GeneralLinearGroup.map (algebraMap K (LocalField v)))
      rational_ordinary_eventually)

def δTorus : Kˣ →* Torus K :=
  (MonoidHom.pi fun v : InfinitePlace K => Units.map (algebraMap K v.Completion).toMonoidHom).prod
    (WeilRestricted.diagonal _ (fun v => Units.map (algebraMap K (LocalField v)).toMonoidHom)
      rational_unit_eventually)

def δPair : PairGL K →* Pair K :=
  (MonoidHom.pi fun v : InfinitePlace K => matrixPairMap 5 5 (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => matrixPairMap 5 5 (algebraMap K (LocalField v)))
      rational_pair_eventually)

def δKer : Kernel K →* Ker K :=
  (MonoidHom.pi fun v : InfinitePlace K => liftKernel (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => liftKernel (algebraMap K (LocalField v)))
      rational_kernel_eventually)

def δGroup : GroupFive K →* Group K :=
  (MonoidHom.pi fun v : InfinitePlace K => liftGroup (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => liftGroup (algebraMap K (LocalField v)))
      rational_group_eventually)

def asPair : Pair K ≃* Ordinary K 5 × Ordinary K 5 :=
  pairEquiv (fun v : FinitePrime K => ordinary v 5) (fun v => ordinary v 5)
    (fun v : InfinitePlace K => GL (Fin 5) v.Completion)
    (fun v => GL (Fin 5) v.Completion)

theorem asPair_δ (p : PairGL K) : asPair K (δPair K p) =
    (δOrdinary K 5 p.1,δOrdinary K 5 p.2) := rfl

def ordinaryU (m : ℕ) : Subgroup (OrdinaryF K m) := integral (fun v => ordinary v m)
def torusU : Subgroup (TorusF K) := integral unit
def pairU : Subgroup (PairF K) := integral pair
def kernelU : Subgroup (KernelF K) := integral kerU
def quotientU : Subgroup (GroupF K) := integral groupU

theorem ordinaryU_compact (m : ℕ) : IsCompact (ordinaryU K m : Set (OrdinaryF K m)) :=
  integral_compact _ (fun v => ordinary_compact v m)
theorem torusU_compact : IsCompact (torusU K : Set (TorusF K)) := integral_compact _ unit_compact
theorem pairU_compact : IsCompact (pairU K : Set (PairF K)) := integral_compact _ pair_compact
theorem kernelU_compact : IsCompact (kernelU K : Set (KernelF K)) := integral_compact _ kerU_compact
theorem quotientU_compact : IsCompact (quotientU K : Set (GroupF K)) := integral_compact _ groupU_compact

theorem ordinaryU_open (m : ℕ) : IsOpen (ordinaryU K m : Set (OrdinaryF K m)) :=
  integral_open _ (fun v => ordinary_open v m)
theorem torusU_open : IsOpen (torusU K : Set (TorusF K)) := integral_open _ unit_open
theorem pairU_open : IsOpen (pairU K : Set (PairF K)) := integral_open _ pair_open
theorem kernelU_open : IsOpen (kernelU K : Set (KernelF K)) := integral_open _ kerU_open
theorem quotientU_open : IsOpen (quotientU K : Set (GroupF K)) := integral_open _ groupU_open

instance ordinary_openFact (m : ℕ) :
    Fact (∀ v : FinitePrime K, IsOpen (ordinary v m : Set (GL (Fin m) (LocalField v)))) :=
  ⟨fun v => ordinary_open v m⟩

instance ordinary_topological (m : ℕ) : IsTopologicalGroup (OrdinaryF K m) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => GL (Fin m) (LocalField v))
    (B:=fun v => ordinary v m)

instance ordinary_locallyCompact (m : ℕ) : LocallyCompactSpace (OrdinaryF K m) :=
  (ordinaryU_compact K m).locallyCompactSpace_of_mem_nhds_of_group
    ((ordinaryU_open K m).mem_nhds (ordinaryU K m).one_mem)

instance unit_openFact :
    Fact (∀ v : FinitePrime K, IsOpen (unit v : Set ((LocalField v)ˣ))) :=
  ⟨fun v => unit_open v⟩

instance unit_topological : IsTopologicalGroup (TorusF K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => (LocalField v)ˣ)
    (B:=fun v => unit v)

instance unit_locallyCompact : LocallyCompactSpace (TorusF K) :=
  (torusU_compact K).locallyCompactSpace_of_mem_nhds_of_group
    ((torusU_open K).mem_nhds (torusU K).one_mem)

instance pair_openFact :
    Fact (∀ v : FinitePrime K, IsOpen (pair v : Set (PairGL (LocalField v)))) :=
  ⟨fun v => pair_open v⟩

instance pair_topological : IsTopologicalGroup (PairF K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => PairGL (LocalField v))
    (B:=fun v => pair v)

instance pair_locallyCompact : LocallyCompactSpace (PairF K) :=
  (pairU_compact K).locallyCompactSpace_of_mem_nhds_of_group
    ((pairU_open K).mem_nhds (pairU K).one_mem)

instance kerU_openFact :
    Fact (∀ v : FinitePrime K, IsOpen (kerU v : Set (Kernel (LocalField v)))) :=
  ⟨fun v => kerU_open v⟩

instance kerU_topological : IsTopologicalGroup (KernelF K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => Kernel (LocalField v))
    (B:=fun v => kerU v)

instance kerU_locallyCompact : LocallyCompactSpace (KernelF K) :=
  (kernelU_compact K).locallyCompactSpace_of_mem_nhds_of_group
    ((kernelU_open K).mem_nhds (kernelU K).one_mem)

instance groupU_openFact :
    Fact (∀ v : FinitePrime K, IsOpen (groupU v : Set (GroupFive (LocalField v)))) :=
  ⟨fun v => groupU_open v⟩

instance groupU_topological : IsTopologicalGroup (GroupF K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => GroupFive (LocalField v))
    (B:=fun v => groupU v)

instance groupU_locallyCompact : LocallyCompactSpace (GroupF K) :=
  (quotientU_compact K).locallyCompactSpace_of_mem_nhds_of_group
    ((quotientU_open K).mem_nhds (quotientU K).one_mem)

end SelmerRank.PfaffianWeilAdeles
