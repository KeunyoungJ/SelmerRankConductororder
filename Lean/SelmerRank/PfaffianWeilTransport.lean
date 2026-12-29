import SelmerRank.PfaffianWeilAdeles

/-! Exact sequences and right selectors on the full adèles. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
set_option Elab.async false
noncomputable section
open Matrix NumberField Set
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.PfaffianWeilTransport
open PfaffianWeilGroup PfaffianWeilLocal PfaffianWeilAdeles
open WeilRestricted (family family_exact prod_exact)
open WeilExtension (RightDomain combine combine_bijective right_domain)

variable (K : Type) [Field K] [NumberField K]

abbrev PGroup (K : Type) [Field K] [NumberField K] := PfaffianWeilAdeles.Group K

def iT : Torus K →* Ker K :=
  (family fun v : InfinitePlace K => central (F:=v.Completion)).prodMap
    (WeilRestricted.map unit kerU (fun _ => central) (fun v _ ht => (central_integral v _).mpr ht))

def pG : Ker K →* PGroup K :=
  (family fun v : InfinitePlace K => project (F:=v.Completion)).prodMap
    (WeilRestricted.map kerU groupU (fun _ => project) (fun _ _ hx => ⟨_,hx,rfl⟩))

def iN : Ker K →* PfaffianWeilAdeles.Pair K :=
  (family fun v : InfinitePlace K => (Kernel v.Completion).subtype).prodMap
    (WeilRestricted.map kerU pair (fun v => (Kernel (LocalField v)).subtype) (fun _ _ hx => hx))

def pT : PfaffianWeilAdeles.Pair K →* Torus K :=
  (family fun v : InfinitePlace K => character (F:=v.Completion)).prodMap
    (WeilRestricted.map pair unit (fun _ => character) (fun v _ hx => character_integral v hx))

def sT : Torus K →* PfaffianWeilAdeles.Pair K :=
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
    exact Subtype.ext (congrArg (fun z : PfaffianWeilAdeles.Pair K => z.1 v) h)
  · apply RestrictedProduct.ext
    intro v
    exact Subtype.ext (congrArg (fun z : PfaffianWeilAdeles.Pair K => z.2 v) h)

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
  · exact funext fun v => matrixCentralTorus_map 5 5 2 1 (-2) (by decide)
      (algebraMap K v.Completion) t
  · exact RestrictedProduct.ext _ _ fun v => matrixCentralTorus_map 5 5 2 1 (-2) (by decide)
      (algebraMap K (LocalField v)) t

theorem δ_project (h : Kernel K) : pG K (δKer K h) = δGroup K (project h) := by
  apply Prod.ext
  · exact funext fun v => (matrixCentralQuotientMap_mk 5 5 2 1 (-2) (by decide)
      (algebraMap K v.Completion) h).symm
  · exact RestrictedProduct.ext _ _ fun v => (matrixCentralQuotientMap_mk 5 5 2 1 (-2) (by decide)
      (algebraMap K (LocalField v)) h).symm

theorem δ_character (g : PairGL K) : pT K (δPair K g) = δTorus K (character g) := by
  apply Prod.ext
  · exact funext fun v => matrixDetPair_map 5 5 2 (algebraMap K v.Completion) g
  · exact RestrictedProduct.ext _ _ fun v => matrixDetPair_map 5 5 2 (algebraMap K (LocalField v)) g

theorem δ_incl (h : Kernel K) : δPair K h.val = iN K (δKer K h) := rfl

variable {K}

def coords (s : PGroup K → Ker K) : Torus K × PGroup K × Torus K → Ordinary K 5 × Ordinary K 5 :=
  fun z => asPair K (combine (iN K) (sT K) (z.1,combine (iT K) s z.2))

theorem coords_bijective (s : PGroup K → Ker K) (hs : ∀ x, pG K (s x) = x) :
    Function.Bijective (coords s) := by
  have hi := combine_bijective (iN K) (pT K) (exact_det K) (iN_injective K) (sT K) (pT_sT K)
  have hj := combine_bijective (iT K) (pG K) (exact_center K) (iT_injective K) s hs
  exact (asPair K).bijective.comp (hi.comp (Function.bijective_id.prodMap hj))

theorem coords_selector (s : PGroup K → Ker K) (hs : ∀ x, pG K (s x) = x)
    {T : Set (Torus K)} {D : Set (PGroup K)} (hT : RightDomain (δTorus K) T)
    (hD : RightDomain (δGroup K) D) :
    RightDomain ((δOrdinary K 5).prodMap (δOrdinary K 5)) (coords s '' (T ×ˢ (D ×ˢ T))) := by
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
      asPair K z * ((δOrdinary K 5).prodMap (δOrdinary K 5)) g ∈ coords s '' (T ×ˢ D ×ˢ T) ↔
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

end SelmerRank.PfaffianWeilTransport
