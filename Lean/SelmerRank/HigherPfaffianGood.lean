import SelmerRank.HigherPfaffianImage
import SelmerRank.HigherPfaffianTangent
import SelmerRank.HigherPfaffianLast
import SelmerRank.HigherWindowActual

/-! For the one-sided count the exact-order condition on a
transporter excludes every forbidden support on every translate. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherWeilNormalized
attribute [local instance] PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K

theorem pfaffian_rational_invariant (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] (c : TorsionCocycle W 5)
    (x : Fin 50 → K) (t : GroupFive L) (ht : Transporter (actualTranslationFive W) c x t) :
    invFive hD N₀ x 0 = W.a₄ ∧ invFive hD N₀ x 1 = W.a₆ := by
  let z : Fin 2 → L := ![algebraMap K L W.a₄,algebraMap K L W.a₆]
  have hz : algebraMap K L ∘ invFive hD N₀ x = z := by
    rw [←invariant_five_map]
    have h : t • sectionFive z = algebraMap K L ∘ x := ht.1
    rw [←h]
    change invFive hD N₀ ((WeilPairAction.five L).act t (sectionFive z)) = _
    rw [invFive_act hInv hD N₀,invFive_section]
  exact ⟨(algebraMap K L).injective (congrFun hz 0),(algebraMap K L).injective (congrFun hz 1)⟩

theorem pfaffian_good_transport (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] (c : TorsionCocycle W 5)
    (hc : cocycleClass c ≠ 0) (x : Fin 50 → K) (t : GroupFive L)
    (ht : Transporter (actualTranslationFive W) c x t) : Good cuspData5 x := by
  let φ := algebraMap K L
  have hz := pfaffian_rational_invariant hInv hD N₀ W c x t ht
  have hd : regular (invFive hD N₀ x) := by
    rw [regular,hz.1,hz.2]
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have hx : pfaffianDiscriminant (φ ∘ x) ≠ 0 := by
    change pfaffianDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←pfaffianDiscriminant_map]
    exact (map_ne_zero φ).mpr (discr_five hD N₀ x hd)
  have he : pfaffianCoordinateModel (φ ∘ x) = (pfaffianCoordinateModel x).map φ := by
    apply Subtype.ext
    funext i
    exact pfaffianCoordinateMatrices_map x φ i
  obtain ⟨hf,hi⟩ := pfaffian_image_geometry (W⁄L) (φ ∘ x) t ht.1
  have hs := pfaffian_tangent_regular hInv _ hx
  rw [he] at hf hi hs
  apply good_five x
  intro k hp
  by_cases hk : k.val < 12
  · let j : Fin 12 := ⟨k.val,hk⟩
    exact pfaffian_forbidden_firstTwelve_baseChange (pfaffianCoordinateModel x) φ hf hs j hp
  · have hk' : k=12 := Fin.ext (by omega)
    rw [hk'] at hp
    exact hc (pfaffian_last_zero W c x t ht (lastPfaffianPattern_from_table _ hp) hf hi)

def OrbitFive (P : (Fin 50 → K) → Prop) (x : Fin 50 → K) :=
  ∀ g : GroupFive K, P (g • x)

theorem orbit_five_smul (P : (Fin 50 → K) → Prop) (g : GroupFive K) (x : Fin 50 → K) :
    OrbitFive P (g • x) ↔ OrbitFive P x := by
  constructor
  · intro h k
    simpa [mul_smul] using h (k*g⁻¹)
  · intro h k
    exact (mul_smul k g x) ▸ h (k*g)

def TransportFive (x : Fin 50 → K) : Prop :=
  ∃ (p : Pair K) (c : TorsionCocycle (shortCurve p) 5), addOrderOf (cocycleClass c) = 5 ∧
    ∃ t, Transporter (actualTranslationFive (shortCurve p)) c x t

theorem transport_five_good (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (x : Fin 50 → K) (h : TransportFive x) : Good cuspData5 x := by
  obtain ⟨p,c,hc,t,ht⟩ := h
  apply pfaffian_good_transport hInv hD N₀ (shortCurve p) c _ x t ht
  intro he
  rw [he,addOrderOf_zero] at hc
  contradiction

end SelmerRank.HigherSiegel
