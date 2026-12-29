import SelmerRank.PfaffianWeilGroup
import SelmerRank.WeilExtension

/-! Compatibility of the two Pfaffian extensions with the rational diagonal
under any field embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Matrix Set
open scoped Classical MatrixGroups

namespace SelmerRank.PfaffianWeilGroup
open WeilExtension

variable {K F : Type} [Field K] [Field F]

abbrev liftKernel (φ : K →+* F) : Kernel K →* Kernel F := matrixDetKernelMap 5 5 2 φ
abbrev liftGroup (φ : K →+* F) : GroupFive K →* GroupFive F :=
  matrixCentralQuotientMap 5 5 2 1 (-2) (by decide) φ

theorem center_selector (φ : K →+* F) (s : GroupFive F → Kernel F)
    (hs : ∀ x, project (s x) = x) {T : Set Fˣ} {D : Set (GroupFive F)}
    (hT : RightDomain (Units.map φ.toMonoidHom) T) (hD : RightDomain (liftGroup φ) D) :
    RightDomain (liftKernel φ) (centerEquiv s hs '' (D ×ˢ T)) := by
  exact right_domain central project project_ker project_surjective
    central project project_ker central_injective (Units.map φ.toMonoidHom) (liftKernel φ) (liftGroup φ)
    (matrixCentralTorus_map 5 5 2 1 (-2) (by decide) φ)
    (fun g => (matrixCentralQuotientMap_mk 5 5 2 1 (-2) (by decide) φ g).symm) s hs hT hD

theorem det_selector (φ : K →+* F) {T : Set Fˣ} {D : Set (Kernel F)}
    (hT : RightDomain (Units.map φ.toMonoidHom) T) (hD : RightDomain (liftKernel φ) D) :
    RightDomain (matrixPairMap 5 5 φ) (detEquiv F '' (T ×ˢ D)) := by
  have exactK : (character (F:=K)).ker = (Kernel K).subtype.range := Subgroup.range_subtype _ |>.symm
  have exactF : (character (F:=F)).ker = (Kernel F).subtype.range := Subgroup.range_subtype _ |>.symm
  exact right_domain (Kernel K).subtype character exactK
    (fun t => ⟨split t,character_split t⟩)
    (Kernel F).subtype character exactF Subtype.val_injective
    (liftKernel φ) (matrixPairMap 5 5 φ) (Units.map φ.toMonoidHom)
    (fun g => (matrixDetKernelMap_apply 5 5 2 φ g).symm)
    (matrixDetPair_map 5 5 2 φ) split character_split hD hT

theorem pair_selector (φ : K →+* F) (s : GroupFive F → Kernel F)
    (hs : ∀ x, project (s x) = x) {T : Set Fˣ} {D : Set (GroupFive F)}
    (hT : RightDomain (Units.map φ.toMonoidHom) T) (hD : RightDomain (liftGroup φ) D) :
    RightDomain (matrixPairMap 5 5 φ) (coordinates s hs '' (T ×ˢ (D ×ˢ T))) := by
  have he : coordinates s hs '' (T ×ˢ (D ×ˢ T)) =
      detEquiv F '' (T ×ˢ (centerEquiv s hs '' (D ×ˢ T))) := by
    ext g
    constructor
    · rintro ⟨⟨u,x,t⟩,⟨hu,hx,ht⟩,rfl⟩
      exact ⟨(u,centerEquiv s hs (x,t)),⟨hu,(x,t),⟨hx,ht⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨u,h⟩,⟨hu,⟨x,t⟩,⟨hx,ht⟩,he⟩,rfl⟩
      change centerEquiv s hs (x,t) = h at he
      subst h
      exact ⟨(u,x,t),⟨hu,hx,ht⟩,rfl⟩
  rw [he]
  exact det_selector φ hT (center_selector φ s hs hT hD)

end SelmerRank.PfaffianWeilGroup
