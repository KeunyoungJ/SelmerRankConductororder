import SelmerRank.HigherGraphCenters

/-! A specialization of a graph chart at its generic tuple is uniquely
determined by its coordinate ratios. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ}

def chartRaw (i : SchemeChartIndex n) (l : Index n) : ChartRing i :=
  algebraMap _ (ChartRing i) (segre (chartFrame i).a (chartFrame i).b
    (rawDirections (chartFrame i).a (chartFrame i).b) l)

theorem chart_raw_value (i : SchemeChartIndex n) (l : Index n) :
    chartEmbedding i (chartRaw i l) =
      (∏ a, baseScale i a)^5 * polynomialInField n (parametrization n l) := by
  change chartValue i (segre _ _ _ l) = _
  rw [raw_segre_map,chartValue_numerators,generic_segre]
  have hb : chartValue i ∘ (chartFrame i).b = baseScale i * (fun _ => 1) := by
    funext a
    rw [Pi.mul_apply,mul_one]
    rfl
  rw [hb]
  exact segre_raw_scale (genericX n) _ _ l

theorem chart_raw_identity (i : SchemeChartIndex n) (l : Index n) :
    chartRaw i l = chartPull i (degreeZeroCoordinate (chartFrame i).key l) *
      chartRaw i (chartFrame i).key := by
  apply chartEmbedding_injective i
  rw [map_mul,chart_raw_value,chart_raw_value,chartEmbedding_coordinate]
  unfold functionCoordinates
  rw [mul_left_comm,mul_right_comm,inv_mul_cancel₀ (generic_ne i),one_mul]


variable {F : Type} [Field F]

theorem chart_raw_specialize (i : SchemeChartIndex n) (φ : ChartRing i →+* F)
    (x : Fin n → F)
    (h : ∀ a, x a * φ (algebraMap _ (ChartRing i) ((chartFrame i).b a)) =
      φ (algebraMap _ (ChartRing i) ((chartFrame i).a a)))
    (hb : ∀ a, φ (algebraMap _ (ChartRing i) ((chartFrame i).b a)) ≠ 0)
    (l : Index n) :
    φ (chartPull i (degreeZeroCoordinate (chartFrame i).key l)) * affine x (chartFrame i).key =
      affine x l := by
  let ψ := φ.comp (algebraMap (BaseRing n) (ChartRing i))
  let b := ψ ∘ (chartFrame i).b
  have ha : ψ ∘ (chartFrame i).a = b * x := by
    funext a
    exact (h a).symm.trans (mul_comm _ _)
  have e (k : Index n) : φ (chartRaw i k) = (∏ a, b a)^5 * affine x k := by
    change ψ (segre _ _ _ k) = _
    rw [raw_segre_map,ha,show ψ ∘ (chartFrame i).b = b * (fun _ => 1) from (mul_one b).symm]
    rw [segre_raw_scale,rawDirections_affine]
    rfl
  have he := congrArg φ (chart_raw_identity i l)
  rw [map_mul,e,e,mul_left_comm] at he
  exact (mul_left_cancel₀ (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun a _ => hb a)) he).symm


variable [CharZero F] [NeZero n]

theorem generic_chart_ratio (f : fieldBase F ⟶ scheme n)
    (p : FieldAtlasLift (atlas n) f) (x : Fin n → F)
    (h : ∀ a, f ≫ (graphTuple n).left ≫ (tupleCoord a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero) (a : Fin n) :
    let i := p.index
    let b := p.eval (algebraMap _ (ChartRing i) ((chartFrame i).b a))
    x a * b = p.eval (algebraMap _ (ChartRing i) ((chartFrame i).a a)) ∧ b ≠ 0 := by
  intro i b
  let v : Bool → ChartRing i := fun c => algebraMap _ (ChartRing i)
    (if c then (chartFrame i).a a else (chartFrame i).b a)
  let k := (chartFrame i).key.1 a
  have hv : v k = 1 := chart_base_choice i a
  have he := h a
  let q : (tupleSpace n).left ⟶ Proj (homogeneousSubmodule Bool ℚ) := (tupleCoord a).left
  change f ≫ (graphTuple n).left ≫ q = _ at he
  rw [←p.fac] at he
  let φ : ChartRing i →+* F := p.eval
  change (Spec.map (CommRingCat.ofHom φ) ≫ chartMap i) ≫ (graphTuple n).left ≫ q = _ at he
  rw [Category.assoc,←Category.assoc (chartMap i) (graphTuple n).left] at he
  change Spec.map (CommRingCat.ofHom φ) ≫
    ((chartMap i ≫ (graphTuple n).left) ≫ (tupleCoord a).left) = _ at he
  erw [graph_chart_coordinates i a,normalized_projective_map] at he
  let z : Bool → F := fun c => if c then x a else 1
  have hz : projectiveValue z false one_ne_zero = normalizedProjective z false rfl := by
    unfold projectiveValue normalizedProjective
    congr 5
    exact congrArg (aeval (R := ℚ)) (show (z false)⁻¹ • z = z by simp [z])
  have hr := normalized_projective_ratio z (φ ∘ v) false k rfl (by simp [hv])
    (hz.symm.trans he.symm)
  refine ⟨hr true,fun hb => ?_⟩
  have e : z k * b = φ (v k) := hr k
  rw [hb,mul_zero,hv,map_one] at e
  exact zero_ne_one e


theorem generic_ambient_of_tuple (f : fieldBase F ⟶ scheme n) (x : Fin n → F)
    (h : ∀ a, f ≫ (graphTuple n).left ≫ (tupleCoord a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero)
    (j : Index n) (hj : affine x j ≠ 0) :
    f ≫ embedding n = projectiveValue (affine x) j hj := by
  let p := fieldAtlasLift (atlas n) f
  let i := p.index
  let k := (chartFrame i).key
  let φ : ChartRing i →+* F := p.eval
  let ψ := φ.comp (chartPull i)
  let z := ψ ∘ chartCoordinate k
  have hz : z k = 1 := by simp [z,chart_coordinate_pivot]
  have hs : f ≫ embedding n = normalizedProjective z k hz := by
    rw [←p.fac,Category.assoc]
    change Spec.map (CommRingCat.ofHom φ) ≫ chartMap i ≫ embedding n = _
    rw [←chartPull_ambient,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (X k) (pivot_mem _) Nat.zero_lt_one = _
    rw [normalizedProjective,←chart_eval_recover k ψ]
  rw [hs]
  let w := (affine x j)⁻¹ • affine x
  have hw : w j = 1 := by simp [w,hj]
  change _ = normalizedProjective w j hw
  apply normalized_projective_congr
  intro l
  have hr := chart_raw_specialize i φ x (fun a => (generic_chart_ratio f p x h a).1)
    (fun a => (generic_chart_ratio f p x h a).2) l
  change z l * affine x k = affine x l at hr
  simp only [w,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm,hr]


theorem field_graph_unique (f g : fieldBase F ⟶ scheme n) (x : Fin n → F)
    (h : ∀ a, f ≫ (graphTuple n).left ≫ (tupleCoord a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero)
    (he : f ≫ (graphTuple n).left = g ≫ (graphTuple n).left)
    (hx : affine x ≠ 0) : f = g := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hg : ∀ a, g ≫ (graphTuple n).left ≫ (tupleCoord a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero := by
    intro a
    erw [←Category.assoc,←he,Category.assoc]
    exact h a
  let : IsClosedImmersion (embedding n) := closedImmersion n
  apply (cancel_mono (embedding n)).mp
  exact (generic_ambient_of_tuple f x h j hj).trans (generic_ambient_of_tuple g x hg j hj).symm

theorem generic_tuple_chart (i : SchemeChartIndex n) (a : Fin n) :
    ((atlas n).generic i ≫ chartMap i) ≫ (graphTuple n).left ≫ (tupleCoord a).left =
      projectiveValue (fun c : Bool => if c then genericX n a else 1) false one_ne_zero := by
  rw [graph_tuple_projection]
  erw [Category.assoc,coordinate_map_chart]
  let L := factorSystem (.inl a)
  have h := projective_generic (atlas n) L i
  let v : Bool → FunctionField n := fun c => if c then genericX n a else 1
  exact h.trans (projective_value_eq v (L.pivot i) false (L.ne i) one_ne_zero)


theorem graph_endo_unique (e : scheme n ⟶ scheme n)
    (he : e ≫ (graphTuple n).left = (graphTuple n).left) : e = 𝟙 _ := by
  have hb : e ≫ toSpec n = toSpec n := by
    rw [←show (graphTuple n).left ≫ (tupleSpace n).hom = toSpec n from (graphTuple n).w,
      ←Category.assoc,he]
  let : IsProper (toSpec n) := proper n
  apply (atlasCover (atlas n)).hom_ext
  intro (i : SchemeChartIndex n)
  change (atlas n).incl i ≫ e = (atlas n).incl i ≫ 𝟙 _
  rw [Category.comp_id]
  let : IsDomain (ChartRing i) := Function.Injective.isDomain _ (chartEmbedding_injective i)
  let : IsDominant ((atlas n).generic i) := (atlas n).generic_dominant i
  apply ext_of_isDominant_of_isSeparated (toSpec n) _ ((atlas n).generic i)
  · rw [←Category.assoc]
    apply (field_graph_unique ((atlas n).generic i ≫ (atlas n).incl i) _ (genericX n)
      (generic_tuple_chart i) _ _).symm
    · rw [Category.assoc (_ ≫ _) e,he]
    · intro h
      have h' := generic_ne i
      rw [generic_segre,genericDirections,rawDirections_affine] at h'
      exact h' (congrFun h _)
  · rw [Category.assoc,hb]

theorem graph_lift_unique {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (hx : genericTuple ρ x) (h : affine x ≠ 0)
    (f g : T ⟶ scheme n) (hf : f ≫ (graphTuple n).left = ρ)
    (hg : g ≫ (graphTuple n).left = ρ) : f = g := by
  let : IsProper (toSpec n) := proper n
  let : IsDominant (genericMap T) := generic_map_dominant T
  apply ext_of_isDominant_of_isSeparated (toSpec n) _ (genericMap T)
  · apply field_graph_unique _ _ x _ _ h
    · intro a
      rw [Category.assoc,←Category.assoc f,hf]
      exact hx a
    · rw [Category.assoc,Category.assoc,hf,hg]
  · rw [←show (graphTuple n).left ≫ (tupleSpace n).hom = toSpec n from (graphTuple n).w,
      ←Category.assoc,←Category.assoc,hf,hg]


theorem principal_center_unique {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (h : principalCenters ρ) (hx : genericTuple ρ x) :
    ∃! f : T ⟶ scheme n, f ≫ (graphTuple n).left = ρ := by
  obtain ⟨j,hj,f,⟨hf,_⟩,_⟩ := principal_center_lift ρ x h hx
  exact ⟨f,hf,fun g hg => graph_lift_unique ρ x hx (fun e => hj (congrFun e j)) g f hg hf⟩

theorem center_model_iso {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (h : principalCenters ρ) (hx : genericTuple ρ x)
    (q : scheme n ⟶ T) (hq : q ≫ ρ = (graphTuple n).left)
    (hT : ∀ e : T ⟶ T, e ≫ ρ = ρ → e = 𝟙 _) :
    ∃ e : scheme n ≅ T, e.hom ≫ ρ = (graphTuple n).left ∧ e.inv ≫ (graphTuple n).left = ρ := by
  obtain ⟨g,hg,_⟩ := principal_center_unique ρ x h hx
  have he : q ≫ g = 𝟙 _ := graph_endo_unique _ (by rw [Category.assoc,hg,hq])
  have he' : g ≫ q = 𝟙 _ := hT _ (by rw [Category.assoc,hq,hg])
  exact ⟨⟨q,g,he,he'⟩,hq,hg⟩

end SelmerRank.HigherRecord
