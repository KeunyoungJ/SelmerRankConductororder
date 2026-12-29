import SelmerRank.HigherPfaffianUnitMotion
import SelmerRank.HigherPfaffianUnitPoint
import SelmerRank.HigherPfaffianUnitLang

/-! Descend the projective action of two proper transporters through the reduction of the short section. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix WeierstrassCurve IsLocalRing
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

variable [CharZero F] [IsAlgClosed F] (A : ValuationSubring F)
local notation "φ" => IsLocalRing.residue A
local notation "ι" => ValuationSubring.subtype A
variable (W : WeierstrassCurve A) [W.IsElliptic] [W.IsShortNF]
local notation "V" => W.map (IsLocalRing.residue A)
local notation "E" => W.map (ValuationSubring.subtype A)

theorem unit_reduced_motion (x : Fin 50 → A) (G H G' H' : Matrix N N A)
    (hd : G.det*H.det^2 = 1) (hd' : G'.det*H'.det^2 = 1)
    (he : pfaffianActionMatrix G H *ᵥ x = SectionKernel.pfaffianSection W.a₄ W.a₆)
    (he' : pfaffianActionMatrix G' H' *ᵥ x = SectionKernel.pfaffianSection W.a₄ W.a₆) :
    ∃ T : (V).toAffine.Point, ∀ P : (V).toAffine.Point,
      let u := G'.map φ *ᵥ pfaffianPoint (V) P
      let z := G.map φ *ᵥ pfaffianPoint (V) (T+P)
      ∀ i j, u i * z j = u j * z i := by
  have hv (B C : Matrix N N A) (h : B.det * C.det^2 = 1) :
      (B.map ι).det * (C.map ι).det^2 = 1 := by
    have hp := congrArg ι h
    rw [map_mul,map_pow,RingHom.map_det,RingHom.map_det,map_one] at hp
    exact hp
  have hv' (B C : Matrix N N A) (h : pfaffianActionMatrix B C *ᵥ x =
      SectionKernel.pfaffianSection W.a₄ W.a₆) :
      pfaffianVectorTransform (ι ∘ x) (B.map ι) (C.map ι) =
        SectionKernel.pfaffianSection (E).a₄ (E).a₆ := by
    rw [←pfaffianActionMatrix_field]
    exact (pfaffianActionVector_map ι B C x).symm.trans
      ((congrArg (ι ∘ ·) h).trans (pfaffianSection_map _ _ _))
  let : (E).IsShortNF := by constructor <;> simp [WeierstrassCurve.map]
  obtain ⟨T,hT⟩ := unit_motion (E) _ _ _ _ _ (hv _ _ hd) (hv _ _ hd') (hv' _ _ he) (hv' _ _ he')
  refine ⟨pointReduction A W T,fun P => ?_⟩
  obtain ⟨Q,rfl⟩ := unit_reduction_onto A W P
  obtain ⟨c,_,h⟩ := hT Q
  have hs := unit_cross_reduction A W G G' Q (T+Q) c h
  rw [reduction_add] at hs
  exact hs


theorem unit_automorphisms {R : Type} [CommRing R] [Algebra R A]
    (x : Fin 50 → R) (G H : Matrix N N A)
    (hd : G.det*H.det^2 = 1)
    (he : pfaffianActionMatrix G H *ᵥ (algebraMap R A ∘ x) =
      SectionKernel.pfaffianSection W.a₄ W.a₆)
    (h₄ : ∃ a : R, algebraMap R A a = W.a₄) (h₆ : ∃ b : R, algebraMap R A b = W.a₆)
    (τ : A ≃ₐ[R] A) :
    ∃ T : (V).toAffine.Point, ∀ P : (V).toAffine.Point,
      let u := (G.map τ).map φ *ᵥ pfaffianPoint (V) P
      let z := G.map φ *ᵥ pfaffianPoint (V) (T+P)
      ∀ i j, u i * z j = u j * z i := by
  have hχ : (G.map τ).det * (H.map τ).det^2 = 1 := by
    have h := congrArg τ.toRingHom hd
    rw [map_mul,map_pow,RingHom.map_det,RingHom.map_det,map_one] at h
    exact h
  have hG : pfaffianActionMatrix (G.map τ) (H.map τ) *ᵥ (algebraMap R A ∘ x) =
      SectionKernel.pfaffianSection W.a₄ W.a₆ := by
    have hz : τ.toRingHom ∘ (algebraMap R A ∘ x) = algebraMap R A ∘ x := by
      funext i
      exact τ.commutes _
    have hs : τ W.a₄ = W.a₄ := by obtain ⟨a,ha⟩ := h₄; rw [←ha,τ.commutes]
    have ht : τ W.a₆ = W.a₆ := by obtain ⟨b,hb⟩ := h₆; rw [←hb,τ.commutes]
    have e := pfaffianActionVector_map τ.toRingHom G H (algebraMap R A ∘ x)
    rw [he,pfaffianSection_map] at e
    change SectionKernel.pfaffianSection (τ W.a₄) (τ W.a₆) =
      pfaffianActionMatrix (G.map τ) (H.map τ) *ᵥ (τ.toRingHom ∘ (algebraMap R A ∘ x)) at e
    rw [hs,ht,hz] at e
    exact e.symm
  exact unit_reduced_motion A W _ _ _ _ _ hd hχ he hG


theorem unit_lang_coordinates_map {k L : Type} [Field k] [Fintype k] [Field L]
    [Algebra k L] [IsAlgClosure k L] (D : WeierstrassCurve k) [D.IsShortNF] [D.IsElliptic]
    (h₂ : (2:k) ≠ 0) (B : WeierstrassCurve L) (hB : B = D⁄L) (T : B.toAffine.Point) :
    ∃ Q : B.toAffine.Point, pfaffianPoint B (Q-T) = FiniteField.frobeniusAlgHom k L ∘ pfaffianPoint B Q := by
  subst B
  exact unit_lang_coordinates D h₂ T

theorem unit_rational_action {k L : Type} [Field k] [Fintype k] [Field L]
    [Algebra k L] [IsAlgClosure k L] (D : WeierstrassCurve k) [D.IsShortNF] [D.IsElliptic]
    (h₂ : (2:k) ≠ 0) (B : WeierstrassCurve L) (hB : B = D⁄L)
    (g g' : Matrix N N L) (hg : g.det ≠ 0)
    (he : ∀ i j, g' i j = FiniteField.frobeniusAlgHom k L (g i j))
    (T : B.toAffine.Point) (hT : ∀ P : B.toAffine.Point,
      let u := g' *ᵥ pfaffianPoint B P
      let z := g *ᵥ pfaffianPoint B (T+P)
      ∀ i j, u i * z j = u j * z i) :
    ∃ (Q : B.toAffine.Point) (v : N → k) (c : L), v ≠ 0 ∧ c ≠ 0 ∧
      algebraMap k L ∘ v = c • (g *ᵥ pfaffianPoint B Q) := by
  obtain ⟨Q,hQ⟩ := unit_lang_coordinates_map D h₂ B hB T
  let u := g *ᵥ pfaffianPoint B Q
  have hn : u ≠ 0 := by
    intro hz
    have hzero := eq_zero_of_mulVec_eq_zero hg hz
    cases Q with
    | zero => exact one_ne_zero (congrFun hzero 4)
    | some x y h => exact one_ne_zero (congrFun hzero 0)
  have ht := hT (Q - T)
  rw [add_sub_cancel,hQ] at ht
  let σ := (FiniteField.frobeniusAlgHom k L).toRingHom
  have h' : g' *ᵥ (FiniteField.frobeniusAlgHom k L ∘ pfaffianPoint B Q) = σ ∘ u := by
    have hg' : g' = g.map σ := Matrix.ext he
    unfold u
    rw [hg']
    exact (funext (σ.map_mulVec g _)).symm
  rw [h'] at ht
  obtain ⟨v,c,hv,hc,h⟩ := unit_projective_descent u hn ht
  exact ⟨Q,v,c,hv,hc,h⟩

end SelmerRank.HigherRecord
