import SelmerRank.HigherFirstCenter

/-! The ideal of a closed immersion at a stalk, computed by the
quotient universal property. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Scheme.IdealSheafData
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]

theorem stalk_ker_factor (t : Y) (h : stalkIdeal i.ker t ≠ ⊤) :
    let J := stalkIdeal i.ker t
    let _ : Nontrivial ((Y.presheaf.stalk t) ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr h
    let _ : IsLocalRing ((Y.presheaf.stalk t) ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    ∃ x : X, i x = t ∧ ∃ g : fieldBase ((Y.presheaf.stalk t) ⧸ J) ⟶ X,
      g ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Y.fromSpecStalk t ∧
      g (IsLocalRing.closedPoint _) = x := by
  intro J _ _
  obtain ⟨g,hg⟩ := (spec_ideal_factor i (Y.fromSpecStalk t) J).mp le_rfl
  refine ⟨_,?_,g,hg,rfl⟩
  change (g ≫ i) (IsLocalRing.closedPoint (CommRingCat.of ((Y.presheaf.stalk t) ⧸ J))) = t
  let q : Y.presheaf.stalk t ⟶ CommRingCat.of ((Y.presheaf.stalk t) ⧸ J) :=
    CommRingCat.ofHom (Ideal.Quotient.mk J)
  let : IsLocalHom q.hom := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [hg]
  change (Spec.map q ≫ Y.fromSpecStalk t) (IsLocalRing.closedPoint _) = t
  exact (congrArg (Y.fromSpecStalk t) (Spec_closedPoint (f := q))).trans
    Scheme.fromSpecStalk_closedPoint

theorem stalk_ker_off (t : Y) (h : t ∉ Set.range i) : stalkIdeal i.ker t = ⊤ := by
  by_contra he
  obtain ⟨x,hx,_⟩ := stalk_ker_factor i t he
  exact h ⟨x,hx⟩

omit [IsClosedImmersion i] in
theorem stalk_ker_le (x : X) : stalkIdeal i.ker (i x) ≤ RingHom.ker (i.stalkMap x).hom := by
  rw [stalkIdeal,spec_ideal_pullback_le]
  change i.ker ≤ (Spec.map (i.stalkMap x) ≫ Y.fromSpecStalk (i x)).ker
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact (X.fromSpecStalk x).le_ker_comp i

theorem stalk_ker_eq (x : X) : stalkIdeal i.ker (i x) = RingHom.ker (i.stalkMap x).hom := by
  refine le_antisymm (stalk_ker_le i x) ?_
  let J := stalkIdeal i.ker (i x)
  by_cases h : J = ⊤
  · rw [show stalkIdeal i.ker (i x) = ⊤ from h]
    exact le_top
  let : Nontrivial ((Y.presheaf.stalk (i x)) ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr h
  let : IsLocalRing ((Y.presheaf.stalk (i x)) ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨x',hx',g,hg,hgx⟩ := stalk_ker_factor i (i x) h
  have hx : x' = x := i.isClosedEmbedding.injective hx'
  subst x'
  let R := CommRingCat.of ((Y.presheaf.stalk (i x)) ⧸ J)
  let g' : Spec R ⟶ X := g
  have hxg : g' (IsLocalRing.closedPoint R) = x := hx
  have hd : ∃ d₀ : X.presheaf.stalk x ⟶ R, Spec.map d₀ ≫ X.fromSpecStalk x = g' := by
    rw [←hxg]
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g'⟩
  obtain ⟨d₀,hd₀⟩ := hd
  have hψ : Spec.map d₀ ≫ X.fromSpecStalk x ≫ i =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Y.fromSpecStalk (i x) := by
    rw [←Category.assoc,hd₀]
    exact hg
  rw [←Scheme.SpecMap_stalkMap_fromSpecStalk,←Category.assoc,←Spec.map_comp,cancel_mono] at hψ
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective hψ)
  intro a ha
  change (i.stalkMap x).hom a = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (CommRingCat.ofHom (Ideal.Quotient.mk J)).hom a = 0
  rw [←he]
  change d₀.hom ((i.stalkMap x).hom a) = 0
  rw [ha,map_zero]

end SelmerRank.HigherRecord
