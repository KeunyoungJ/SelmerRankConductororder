import SelmerRank.QuadricWeilGroup
import SelmerRank.PfaffianWeilAdeles

/-! Full adelic determinant and central extensions of the level-four group. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5400
noncomputable section
open Matrix NumberField Filter Set
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.QuadricWeilAdeles
open QuadricWeilGroup QuadricWeilLocal WeilRestricted
open PfaffianWeilAdeles (Torus Ordinary δTorus δOrdinary)
open PfaffianWeilLocal (unit ordinary)

variable (K : Type) [Field K] [NumberField K]

abbrev PairF := Space (fun v : FinitePrime K => pair v)
abbrev KernelF := Space (fun v : FinitePrime K => kerU v)
abbrev GroupF := Space (fun v : FinitePrime K => groupU v)

abbrev Pair := (∀ v : InfinitePlace K, PairGL v.Completion) × PairF K
abbrev Ker := (∀ v : InfinitePlace K, Kernel v.Completion) × KernelF K
abbrev Group := (∀ v : InfinitePlace K, GroupFour v.Completion) × GroupF K

def δPair : PairGL K →* Pair K :=
  (MonoidHom.pi fun v : InfinitePlace K => matrixPairMap 2 4 (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => matrixPairMap 2 4 (algebraMap K (LocalField v)))
      rational_pair_eventually)

def δKer : Kernel K →* Ker K :=
  (MonoidHom.pi fun v : InfinitePlace K => liftKernel (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => liftKernel (algebraMap K (LocalField v)))
      rational_kernel_eventually)

def δGroup : GroupFour K →* Group K :=
  (MonoidHom.pi fun v : InfinitePlace K => liftGroup (algebraMap K v.Completion)).prod
    (WeilRestricted.diagonal _ (fun v => liftGroup (algebraMap K (LocalField v)))
      rational_group_eventually)

def asPair : Pair K ≃* Ordinary K 2 × Ordinary K 4 :=
  pairEquiv (fun v : FinitePrime K => ordinary v 2) (fun v => ordinary v 4)
    (fun v : InfinitePlace K => GL (Fin 2) v.Completion)
    (fun v => GL (Fin 4) v.Completion)

theorem asPair_δ (p : PairGL K) : asPair K (δPair K p) =
    (δOrdinary K 2 p.1,δOrdinary K 4 p.2) := rfl

def pairU : Subgroup (PairF K) := integral pair
def kernelU : Subgroup (KernelF K) := integral kerU
def quotientU : Subgroup (GroupF K) := integral groupU

theorem pairU_compact : IsCompact (pairU K : Set (PairF K)) := integral_compact _ pair_compact
theorem kernelU_compact : IsCompact (kernelU K : Set (KernelF K)) := integral_compact _ kerU_compact
theorem quotientU_compact : IsCompact (quotientU K : Set (GroupF K)) := integral_compact _ groupU_compact

theorem pairU_open : IsOpen (pairU K : Set (PairF K)) := integral_open _ pair_open
theorem kernelU_open : IsOpen (kernelU K : Set (KernelF K)) := integral_open _ kerU_open
theorem quotientU_open : IsOpen (quotientU K : Set (GroupF K)) := integral_open _ groupU_open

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
    Fact (∀ v : FinitePrime K, IsOpen (groupU v : Set (GroupFour (LocalField v)))) :=
  ⟨fun v => groupU_open v⟩

instance groupU_topological : IsTopologicalGroup (GroupF K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K => GroupFour (LocalField v))
    (B:=fun v => groupU v)

instance groupU_locallyCompact : LocallyCompactSpace (GroupF K) :=
  (quotientU_compact K).locallyCompactSpace_of_mem_nhds_of_group
    ((quotientU_open K).mem_nhds (quotientU K).one_mem)

open WeilRestricted (family family_exact prod_exact)
open WeilExtension (RightDomain combine combine_bijective right_domain)
def iT : Torus K →* Ker K :=
  (family fun v : InfinitePlace K => central (F:=v.Completion)).prodMap
    (WeilRestricted.map unit kerU (fun _ => central) (fun v _ ht => (central_integral v _).mpr ht))

def pG : Ker K →* Group K :=
  (family fun v : InfinitePlace K => project (F:=v.Completion)).prodMap
    (WeilRestricted.map kerU groupU (fun _ => project) (fun _ _ hx => ⟨_,hx,rfl⟩))

def iN : Ker K →* QuadricWeilAdeles.Pair K :=
  (family fun v : InfinitePlace K => (Kernel v.Completion).subtype).prodMap
    (WeilRestricted.map kerU pair (fun v => (Kernel (LocalField v)).subtype) (fun _ _ hx => hx))

def pT : QuadricWeilAdeles.Pair K →* Torus K :=
  (family fun v : InfinitePlace K => character (F:=v.Completion)).prodMap
    (WeilRestricted.map pair unit (fun _ => character) (fun v _ hx => character_integral v hx))

def sT : Torus K →* QuadricWeilAdeles.Pair K :=
  (family fun v : InfinitePlace K => split (F:=v.Completion)).prodMap
    (WeilRestricted.map unit pair (fun _ => split) (fun v _ hx => split_integral v hx))

theorem iT_injective : Function.Injective (iT K) := by
  intro x y h
  apply Prod.ext
  · funext v
    exact central_injective (congrArg (fun z : Ker K => z.1 v) h)
  · apply RestrictedProduct.ext
    intro v
    exact central_injective (congrArg (fun z : Ker K => z.2 v) h)

theorem iN_injective : Function.Injective (iN K) := by
  intro x y h
  apply Prod.ext
  · funext v
    exact Subtype.ext (congrArg (fun z : QuadricWeilAdeles.Pair K => z.1 v) h)
  · apply RestrictedProduct.ext
    intro v
    exact Subtype.ext (congrArg (fun z : QuadricWeilAdeles.Pair K => z.2 v) h)

theorem pG_surjective : Function.Surjective (pG K) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := WeilRestricted.family_surjective
    (fun v : InfinitePlace K => project (F:=v.Completion)) (fun _ => project_surjective) x
  obtain ⟨b,hb⟩ := WeilRestricted.map_surjective kerU groupU
    (fun v : FinitePrime K => project (F:=LocalField v)) (fun _ _ hx => ⟨_,hx,rfl⟩)
    (fun _ => project_surjective) (fun _ _ hx => hx) y
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem exact_center : (pG K).ker = (iT K).range := by
  apply prod_exact
  · exact family_exact _ _ (fun _ => project_ker)
  · exact WeilRestricted.map_exact _ _ _ _ _ _ _ (fun _ => project_ker)
      (fun v n => (central_integral v n).mp)

theorem exact_det : (pT K).ker = (iN K).range := by
  apply prod_exact
  · exact family_exact _ _ (fun _ => (Subgroup.range_subtype _).symm)
  · exact WeilRestricted.map_exact _ _ _ _ _ _ _ (fun _ => (Subgroup.range_subtype _).symm)
      (fun _ _ h => h)

theorem pT_sT (u : Torus K) : pT K (sT K u) = u := by
  apply Prod.ext
  · exact funext fun v => character_split (u.1 v)
  · exact RestrictedProduct.ext _ _ fun v => character_split (u.2 v)

theorem δ_center (t : Kˣ) : δKer K (central t) = iT K (δTorus K t) := by
  apply Prod.ext
  · exact funext fun v => matrixCentralTorus_map 2 4 1 (-2) 1 (by decide)
      (algebraMap K v.Completion) t
  · exact RestrictedProduct.ext _ _ fun v => matrixCentralTorus_map 2 4 1 (-2) 1 (by decide)
      (algebraMap K (LocalField v)) t

theorem δ_project (h : Kernel K) : pG K (δKer K h) = δGroup K (project h) := by
  apply Prod.ext
  · exact funext fun v => (matrixCentralQuotientMap_mk 2 4 1 (-2) 1 (by decide)
      (algebraMap K v.Completion) h).symm
  · exact RestrictedProduct.ext _ _ fun v => (matrixCentralQuotientMap_mk 2 4 1 (-2) 1 (by decide)
      (algebraMap K (LocalField v)) h).symm

theorem δ_character (g : PairGL K) : pT K (δPair K g) = δTorus K (character g) := by
  apply Prod.ext
  · exact funext fun v => matrixDetPair_map 2 4 1 (algebraMap K v.Completion) g
  · exact RestrictedProduct.ext _ _ fun v => matrixDetPair_map 2 4 1 (algebraMap K (LocalField v)) g

theorem δ_incl (h : Kernel K) : δPair K h.val = iN K (δKer K h) := rfl

variable {K}

def coords (s : Group K → Ker K) : Torus K × Group K × Torus K → Ordinary K 2 × Ordinary K 4 :=
  fun z => asPair K (combine (iN K) (sT K) (z.1,combine (iT K) s z.2))

theorem coords_bijective (s : Group K → Ker K) (hs : ∀ x, pG K (s x) = x) :
    Function.Bijective (coords s) := by
  have hi := combine_bijective (iN K) (pT K) (exact_det K) (iN_injective K) (sT K) (pT_sT K)
  have hj := combine_bijective (iT K) (pG K) (exact_center K) (iT_injective K) s hs
  exact (asPair K).bijective.comp (hi.comp (Function.bijective_id.prodMap hj))

theorem coords_selector (s : Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    {T : Set (Torus K)} {D : Set (Group K)} (hT : RightDomain (δTorus K) T)
    (hD : RightDomain (δGroup K) D) :
    RightDomain ((δOrdinary K 2).prodMap (δOrdinary K 4)) (coords s '' (T ×ˢ (D ×ˢ T))) := by
  have h₁ := right_domain central project project_ker project_surjective
    (iT K) (pG K) (exact_center K) (iT_injective K) (δTorus K) (δKer K) (δGroup K)
    (δ_center K) (δ_project K) s hs hT hD
  have h₂ := right_domain (Kernel K).subtype character (Subgroup.range_subtype _).symm
    (fun t => ⟨split t,character_split t⟩)
    (iN K) (pT K) (exact_det K) (iN_injective K) (δKer K) (δPair K) (δTorus K)
    (δ_incl K) (δ_character K) (sT K) (pT_sT K) h₁ hT
  intro y
  obtain ⟨z,rfl⟩ := (asPair K).surjective y
  have he (g : PairGL K) :
      asPair K z * ((δOrdinary K 2).prodMap (δOrdinary K 4)) g ∈ coords s '' (T ×ˢ D ×ˢ T) ↔
      z * δPair K g ∈ combine (iN K) (sT K) '' (T ×ˢ (combine (iT K) s '' (D ×ˢ T))) := by
    change asPair K z * asPair K (δPair K g) ∈ _ ↔ _
    rw [← map_mul]
    constructor
    · rintro ⟨⟨u,x,t⟩,⟨hu,hx,ht⟩,h⟩
      exact ⟨(u,combine (iT K) s (x,t)),⟨hu,(x,t),⟨hx,ht⟩,rfl⟩,(asPair K).injective h⟩
    · rintro ⟨⟨u,h⟩,⟨hu,⟨x,t⟩,⟨hx,ht⟩,e⟩,h'⟩
      change combine (iT K) s (x,t) = h at e
      subst h
      exact ⟨(u,x,t),⟨hu,hx,ht⟩,congrArg (asPair K) h'⟩
  exact (existsUnique_congr he).mpr (h₂ z)


theorem coords_swap_selector (s : Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    {T : Set (Torus K)} {D : Set (Group K)} (hT : RightDomain (δTorus K) T)
    (hD : RightDomain (δGroup K) D) :
    RightDomain ((δOrdinary K 4).prodMap (δOrdinary K 2))
      ((Prod.swap ∘ coords s) '' (T ×ˢ (D ×ˢ T))) := by
  intro y
  have h := coords_selector s hs hT hD y.swap
  rw [Set.image_comp]
  have he (g : GL (Fin 4) K × GL (Fin 2) K) :
      y * ((δOrdinary K 4).prodMap (δOrdinary K 2)) g ∈
        Prod.swap '' (coords s '' (T ×ˢ (D ×ˢ T))) ↔
      y.swap * ((δOrdinary K 2).prodMap (δOrdinary K 4)) g.swap ∈
        coords s '' (T ×ˢ (D ×ˢ T)) := by
    constructor
    · rintro ⟨z,hz,he⟩
      rw [show y.swap * ((δOrdinary K 2).prodMap (δOrdinary K 4)) g.swap = z from
        (congrArg Prod.swap he).symm]
      exact hz
    · intro hg
      exact ⟨_,hg,rfl⟩
  obtain ⟨g,hg,hu⟩ := h
  exact ⟨g.swap,(he _).mpr hg,fun a ha => congrArg Prod.swap (hu _ ((he a).mp ha))⟩

end SelmerRank.QuadricWeilAdeles
