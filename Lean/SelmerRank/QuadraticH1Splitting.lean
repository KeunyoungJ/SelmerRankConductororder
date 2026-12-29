import SelmerRank.QuadraticH1Maps

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)
variable (hχ : IsLocallyConstant (bit χ))
variable (ρ : G →* AddMonoid.End M) (m : ℕ)
variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))

local notation "ρH" => restrictedAction χ ρ
local notation "ρT" => signTwist χ ρ
local notation "hH" => restrictedAction_locallyConstant χ ρ hρ
local notation "hT" => signTwist_locallyConstant χ hχ ρ hρ
local notation "R₊" => restrictH1 χ ρ m hρ ρH hH (restrictedAction_match χ ρ)
local notation "R₋" => restrictH1 χ ρT m hT ρH hH (restrictedAction_twist_match χ ρ)
local notation "T₊" => transferH1 χ τ hτ hχ ρ m hρ ρH hH (restrictedAction_match χ ρ)
local notation "T₋" => transferH1 χ τ hτ hχ ρT m hT ρH hH (restrictedAction_twist_match χ ρ)

theorem signedTransferH1_restrictH1 (x : continuousTorsionH1 ρ m hρ) :
    T₋ (R₊ x) = 0 := by
  obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ m hρ x
  rw [restrictH1_class,transferH1_class,← map_zero (continuousTorsionClass ρT m hT)]
  have hc := c.property
  let P : (nsmulAddMonoidHom (α:=M) m).ker := ⟨∑ t : ZMod 2, bitSign t • c.val (rep τ t),by
    change m • (∑ t : ZMod 2, bitSign t • c.val (rep τ t)) = 0
    rw [Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [smul_comm,hc.2.1,zsmul_zero]⟩
  apply continuousTorsionClass_eq ρT m hT _ _ P
  intro g
  change transfer χ τ hτ ρT (fun h => c.val h) g = 0 + ρT g P-P
  rw [zero_add,signedTransfer_restrict χ τ hτ ρ c.val hc.2.2]

theorem transferH1_signedRestrictH1 (x : continuousTorsionH1 ρT m hT) :
    T₊ (R₋ x) = 0 := by
  obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρT m hT x
  rw [restrictH1_class,transferH1_class,← map_zero (continuousTorsionClass ρ m hρ)]
  have hc := c.property
  let P : (nsmulAddMonoidHom (α:=M) m).ker := ⟨∑ t : ZMod 2, bitSign t • c.val (rep τ t),by
    change m • (∑ t : ZMod 2, bitSign t • c.val (rep τ t)) = 0
    rw [Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [smul_comm,hc.2.1,zsmul_zero]⟩
  apply continuousTorsionClass_eq ρ m hρ _ _ P
  intro g
  change transfer χ τ hτ ρ (fun h => c.val h) g = 0 + ρ g P-P
  have he := signedTransfer_restrict χ τ hτ ρT c.val hc.2.2 g
  rw [signTwist_twice] at he
  exact he.trans (by rw [zero_add])

theorem restrictH1_transfers_sum (x : continuousTorsionH1 ρH m hH) :
    R₊ (T₊ x) + R₋ (T₋ x) = 2 • x := by
  obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρH m hH x
  rw [transferH1_class,transferH1_class,restrictH1_class,restrictH1_class,← map_add,← map_nsmul]
  congr 1
  ext g
  exact restrict_transfers_sum χ τ hτ ρ c.val g

def quadraticH1Sum :
    continuousTorsionH1 ρ m hρ × continuousTorsionH1 ρT m hT →+ continuousTorsionH1 ρH m hH :=
  R₊.coprod R₋

def quadraticH1Trace :
    continuousTorsionH1 ρH m hH →+ continuousTorsionH1 ρ m hρ × continuousTorsionH1 ρT m hT :=
  T₊.prod T₋

theorem quadraticH1Sum_trace (x : continuousTorsionH1 ρH m hH) :
    quadraticH1Sum χ hχ ρ m hρ (quadraticH1Trace χ τ hτ hχ ρ m hρ x) = 2 • x :=
  restrictH1_transfers_sum χ τ hτ hχ ρ m hρ x

theorem quadraticH1Trace_sum (x : continuousTorsionH1 ρ m hρ × continuousTorsionH1 ρT m hT) :
    quadraticH1Trace χ τ hτ hχ ρ m hρ (quadraticH1Sum χ hχ ρ m hρ x) = 2 • x := by
  apply Prod.ext
  · change T₊ (R₊ x.1 + R₋ x.2) = 2 • x.1
    rw [map_add,transferH1_restrictH1,transferH1_signedRestrictH1,add_zero]
  · change T₋ (R₊ x.1 + R₋ x.2) = 2 • x.2
    rw [map_add,signedTransferH1_restrictH1,transferH1_restrictH1,zero_add]

end QuadraticTransfer
end SelmerRank
