import SelmerRank.HigherAtlasBoundary
import SelmerRank.HigherWeilHeightComparison

/-! Frames in a common function field, with the transition of two
local choices constant on their overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] {F : Type} [Field F]
    {I C : Type} {n : ℕ} (A : CartierAtlas W F I n)

def atlasIndex (x : W) : I := (A.cover x).choose

omit [AlgebraicGeometry.IsIntegral W] in
theorem atlas_index_mem (x : W) : x ∈ Set.range (A.incl (atlasIndex A x)) :=
  (A.cover x).choose_spec

theorem atlas_generic_mem (i : I) : genericPoint W ∈ Set.range (A.incl i) :=
  ⟨A.generic i (genericPoint (Spec (CommRingCat.of F))),atlas_generic_point A i⟩

def systemGenerator (k : I) (L : A.System C) (i : I) : W.functionField :=
  (atlasFunctionField A k).symm (L.generator i)

theorem system_generator_ne (k : I) (L : A.System C) (i : I) :
    systemGenerator A k L i ≠ 0 :=
  (map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr (L.ne i)

theorem system_frame_at (k i : I) (L : A.System C) (x : W)
    (hx : x ∈ Set.range (A.incl i)) :
    ∃ u : (W.presheaf.stalk x)ˣ, algebraMap _ W.functionField u.val =
      systemGenerator A k L i / systemGenerator A k L (atlasIndex A x) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,hy⟩ := atlas_index_mem A x
  let j := atlasIndex A x
  have he := system_stalk_frame A k i j y z (hz.trans hy.symm) L
  unfold systemGenerator
  change ∃ u : (W.presheaf.stalk x)ˣ, algebraMap _ W.functionField u.val =
    (atlasFunctionField A k).symm (L.generator i) / (atlasFunctionField A k).symm (L.generator j)
  rw [←hy]
  exact he


def systemFrame (k i : I) (L : A.System C) (x : W) : (W.presheaf.stalk x)ˣ :=
  if hx : x ∈ Set.range (A.incl i) then (system_frame_at A k i L x hx).choose else 1

theorem system_frame_value (k i : I) (L : A.System C) (x : W)
    (hx : x ∈ Set.range (A.incl i)) :
    algebraMap _ W.functionField (systemFrame A k i L x).val =
      systemGenerator A k L i / systemGenerator A k L (atlasIndex A x) := by
  rw [systemFrame,dite_eq_left hx]
  exact (system_frame_at A k i L x hx).choose_spec

theorem system_frame_ratio (k i j : I) (L : A.System C) (x : W)
    (hi : x ∈ Set.range (A.incl i)) (hj : x ∈ Set.range (A.incl j)) :
    algebraMap _ W.functionField ((systemFrame A k i L x)⁻¹ * systemFrame A k j L x).val =
      systemGenerator A k L j / systemGenerator A k L i := by
  let u := systemFrame A k i L x
  have he : algebraMap _ W.functionField (u⁻¹).val = (algebraMap _ W.functionField u.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [←map_mul,Units.inv_mul,map_one])
  change algebraMap _ W.functionField ((u⁻¹).val * (systemFrame A k j L x).val) = _
  rw [map_mul,he,system_frame_value A k j L x hj,show u = _ from rfl,system_frame_value A k i L x hi]
  field_simp [system_generator_ne]

theorem system_frame_transition (k i j : I) (L : A.System C) (x : W)
    (hi : x ∈ Set.range (A.incl i)) (hj : x ∈ Set.range (A.incl j)) :
    ∀ᶠ y in nhds x,
      algebraMap _ W.functionField ((systemFrame A k i L y)⁻¹ * systemFrame A k j L y).val =
      (@algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W)))
        ((systemFrame A k i L (genericPoint W))⁻¹ *
        systemFrame A k j L (genericPoint W)).val := by
  let : IsOpenImmersion (A.incl i) := A.immersion i
  let : IsOpenImmersion (A.incl j) := A.immersion j
  filter_upwards [(A.incl i).isOpenEmbedding.isOpen_range.mem_nhds hi,
    (A.incl j).isOpenEmbedding.isOpen_range.mem_nhds hj] with y hy hy'
  exact (system_frame_ratio A k i j L y hy hy').trans
    (system_frame_ratio A k i j L _ (atlas_generic_mem A i) (atlas_generic_mem A j)).symm


theorem system_section_at (k : I) (L : A.System C) (c : C) (x : W) :
    ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
      (atlasFunctionField A k).symm (L.sectionValue c) / systemGenerator A k L (atlasIndex A x) := by
  obtain ⟨y,hy⟩ := atlas_index_mem A x
  let j := atlasIndex A x
  change ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
    (atlasFunctionField A k).symm (L.sectionValue c) / systemGenerator A k L j
  rw [←hy]
  exact ⟨_,atlas_section_stalk A k j y L c⟩

def systemSection (k : I) (L : A.System C) (c : C) (x : W) : W.presheaf.stalk x :=
  (system_section_at A k L c x).choose

theorem system_section_value (k : I) (L : A.System C) (c : C) (x : W) :
    algebraMap _ W.functionField (systemSection A k L c x) =
      (atlasFunctionField A k).symm (L.sectionValue c) / systemGenerator A k L (atlasIndex A x) :=
  (system_section_at A k L c x).choose_spec

theorem system_section_pivot (k : I) (L : A.System C) (x : W) :
    systemSection A k L (L.pivot (atlasIndex A x)) x = 1 := by
  apply IsFractionRing.injective _ W.functionField
  rw [system_section_value,map_one]
  exact div_self (system_generator_ne A k L _)

theorem system_section_frame (k i : I) (L : A.System C) (x : W)
    (hi : x ∈ Set.range (A.incl i)) :
    systemSection A k L (L.pivot i) x = (systemFrame A k i L x).val := by
  apply IsFractionRing.injective _ W.functionField
  rw [system_section_value,system_frame_value _ _ _ _ _ hi]
  rfl


theorem system_section_chart (k i : I) (L : A.System C) (c : C) (y : A.Patch i) :
    systemSection A k L c (A.incl i y) =
      atlasStalk A i y (L.entry i c) * (systemFrame A k i L (A.incl i y)).val := by
  apply IsFractionRing.injective _ W.functionField
  rw [map_mul,system_section_value,atlas_section_stalk,
    system_frame_value _ _ _ _ _ (Set.mem_range_self y)]
  change _ = (_ / systemGenerator A k L i) *
    (systemGenerator A k L i / systemGenerator A k L (atlasIndex A (A.incl i y)))
  rw [div_mul_div_cancel₀ (system_generator_ne A k L i)]

theorem system_section_ratio (k i : I) (L : A.System C) (c : C) (y : A.Patch i) :
    systemSection A k L c (A.incl i y) *
      ((systemFrame A k i L (A.incl i y))⁻¹).val = atlasStalk A i y (L.entry i c) := by
  rw [system_section_chart, mul_assoc,Units.mul_inv,mul_one]


omit [AlgebraicGeometry.IsIntegral W] in
theorem atlas_stalk_evaluate {K : Type} [Field K] (i : I) (φ : A.RingAt i →+* K)
    (x : A.RingAt i) :
    let f := Spec.map (CommRingCat.ofHom φ)
    let y := f (IsLocalRing.closedPoint K)
    (Scheme.stalkClosedPointTo (f ≫ A.incl i)).hom (atlasStalk A i y x) = φ x := by
  intro f y
  let : IsOpenImmersion (A.incl i) := A.immersion i
  rw [Scheme.stalkClosedPointTo_comp]
  change (Scheme.stalkClosedPointTo f).hom
    (((A.incl i).stalkMap y).hom (atlasStalk A i y x)) = _
  have ht : ((A.incl i).stalkMap y).hom (atlasStalk A i y x) =
      StructureSheaf.toStalk (CommRingCat.of (A.RingAt i)) y x :=
    IsIso.inv_hom_id_apply ((A.incl i).stalkMap y) _
  rw [ht]
  have h := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom φ)
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
    ((Scheme.ΓSpecIso (CommRingCat.of (A.RingAt i))).inv.hom x)
  rw [CommRingCat.hom_comp,CommRingCat.hom_comp] at he
  exact he.trans (congrArg φ (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (A.RingAt i))) x))


theorem system_value_in_chart {K : Type} [Field K] (k i : I) (L : A.System C)
    (φ : A.RingAt i →+* K) :
    let f := Spec.map (CommRingCat.ofHom φ)
    let P := f ≫ A.incl i
    let y := P (IsLocalRing.closedPoint K)
    let t := (Scheme.stalkClosedPointTo P).hom
    ∃ a : K, a ≠ 0 ∧ (fun c => t (systemSection A k L c y)) =
      a • (fun c => φ (L.entry i c)) := by
  intro f P y t
  let z := f (IsLocalRing.closedPoint K)
  let u := systemFrame A k i L y
  refine ⟨t u.val,(u.isUnit.map t).ne_zero,?_⟩
  funext c
  change t (systemSection A k L c (A.incl i z)) = t u.val * φ (L.entry i c)
  rw [system_section_chart]
  exact (map_mul t _ _).trans ((mul_comm _ _).trans
    (congrArg (t u.val * ·) (atlas_stalk_evaluate A i φ (L.entry i c))))


def sectionVector {K : Type} [Field K] (k : I) (L : A.System C) (P : fieldBase K ⟶ W) :
    C → K := fun c => (Scheme.stalkClosedPointTo P).hom
      (systemSection A k L c (P (IsLocalRing.closedPoint K)))

theorem section_vector_eq {K : Type} [Field K] (k : I) (L : A.System C)
    (P : fieldBase K ⟶ W) (p : FieldAtlasLift A P) :
    ∃ a : K, a ≠ 0 ∧ sectionVector A k L P = a • fieldSystemVector L p := by
  have h := system_value_in_chart A k p.index L p.eval
  change ∃ a : K, a ≠ 0 ∧
    sectionVector A k L (Spec.map (CommRingCat.ofHom p.eval) ≫ A.incl p.index) =
      a • fieldSystemVector L p at h
  rw [p.fac] at h
  exact h

theorem section_height_eq {K : Type} [Field K] [NumberField K] [Finite C]
    (k : I) (L : A.System C) (P : fieldBase K ⟶ W) :
    Height.logHeight (sectionVector A k L P) = fieldSystemHeight L P := by
  let p := fieldAtlasLift A P
  obtain ⟨a,ha,he⟩ := section_vector_eq A k L P p
  rw [he,fieldSystemHeight_eq L p]
  exact Height.logHeight_smul_eq_logHeight _ ha


def absoluteSystemHeight [Finite C] (L : A.System C) (w : W) : ℝ :=
  if h : ∃ r : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (P : fieldBase E ⟶ W),
      P (IsLocalRing.closedPoint E) = w ∧ r = fieldSystemHeight L P / Module.finrank ℚ E then
    h.choose else 0

omit [AlgebraicGeometry.IsIntegral W] in
theorem absolute_system_height_eq [Finite C] {E : Type} [Field E] [NumberField E]
    (L : A.System C) (P : fieldBase E ⟶ W) :
    absoluteSystemHeight A L (P (IsLocalRing.closedPoint E)) =
      fieldSystemHeight L P / Module.finrank ℚ E := by
  have h : ∃ r : ℝ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Q : fieldBase K ⟶ W),
      Q (IsLocalRing.closedPoint K) = P (IsLocalRing.closedPoint E) ∧
        r = fieldSystemHeight L Q / Module.finrank ℚ K := ⟨_,E,‹_›,‹_›,P,rfl,rfl⟩
  rw [absoluteSystemHeight,dite_eq_left h]
  obtain ⟨K,_,_,Q,hq,he⟩ := h.choose_spec
  exact he.trans (fieldSystemHeight_sameSupport A L Q P hq)

theorem absolute_system_section_height [Finite C] (k : I) {E : Type} [Field E] [NumberField E]
    (L : A.System C) (P : fieldBase E ⟶ W) :
    absoluteSystemHeight A L (P (IsLocalRing.closedPoint E)) =
      Height.logHeight (sectionVector A k L P) / Module.finrank ℚ E := by
  rw [absolute_system_height_eq,section_height_eq]


omit [AlgebraicGeometry.IsIntegral W] in
theorem absolute_system_error [Finite C] (L : A.System C) :
    SystemHeightError L (absoluteSystemHeight A L) 0 := by
  intro E _ _ P p
  rw [absolute_system_height_eq,fieldSystemHeight_eq L p,sub_self,abs_zero]

omit [AlgebraicGeometry.IsIntegral W] in
theorem absolute_system_difference (L : A.Difference) {E : Type} [Field E] [NumberField E]
    (P : fieldBase E ⟶ W) :
    absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E)) =
      absoluteSystemHeight A L.pos (P (IsLocalRing.closedPoint E)) -
        absoluteSystemHeight A L.neg (P (IsLocalRing.closedPoint E)) := by
  rw [absolute_height_eq,absolute_system_height_eq,absolute_system_height_eq,fieldDifferenceHeight,
    sub_div]

end SelmerRank.HigherRecord
