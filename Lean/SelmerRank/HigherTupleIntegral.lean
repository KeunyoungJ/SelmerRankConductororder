import SelmerRank.HigherDoubleModel

/-! The affine chart with all denominators nonzero is schematically dense
in the product of projective lines. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization
variable {n : ℕ} [NeZero n] {R : Type} [CommRing R] [Algebra ℚ R]

omit [NeZero n] in
theorem tuple_chart_exists (b : Fin n → Bool) (x : Fin n → R) :
    ∃ f : fieldBase R ⟶ (tupleSpace n).left, ∀ i, f ≫ (tupleCoord i).left = firstLine (b i) (x i) := by
  let a := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))
  let u (i : Fin n) : a ⟶ lineSpace := Over.homMk (firstLine (b i) (x i)) (by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _))
  refine ⟨(Limits.Pi.lift u).left,fun i => ?_⟩
  exact congrArg (fun g : a ⟶ lineSpace => g.left) (Limits.Pi.lift_comp_π u i)

theorem tuple_chart_specialize [IsLocalRing R] (f : fieldBase R ⟶ (tupleSpace n).left) :
    ∃ (b : Fin n → Bool) (g : fieldBase (MvPolynomial (Fin n) ℚ) ⟶ (tupleSpace n).left)
      (φ : MvPolynomial (Fin n) ℚ →+* R),
      (∀ i, g ≫ (tupleCoord i).left = firstLine (b i) (X i)) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ g = f := by
  choose v b hv he using fun i => @normalized_projective_exists Bool R _ _ _
    (f ≫ (tupleCoord i).left)
  obtain ⟨g,hg⟩ := tuple_chart_exists b (X (R := ℚ))
  let φ := (aeval (R := ℚ) (fun i => v i (!(b i)))).toRingHom
  refine ⟨b,g,φ,hg,?_⟩
  apply first_tuple_ext
  intro i
  rw [Category.assoc,hg,first_line_map]
  refine Eq.trans ?_ (he i).symm
  apply normalized_projective_congr
  intro j
  rw [hv,mul_one]
  by_cases hj : j = b i
  · rw [hj,first_value_pivot,hv]
  · have e := (by decide : ∀ a c : Bool, a ≠ c → a = !c) j (b i) hj
    rw [firstValue,ite_eq_right hj,e]
    simp [φ]


omit [NeZero n] in
theorem tuple_generic_nonzero (i : Fin n) : genericX n i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (BaseRing n) (FunctionField n))).mpr (X_ne_zero i)

theorem tuple_chart_overlap (b : Fin n → Bool) (f g : fieldBase (BaseRing n) ⟶ (tupleSpace n).left)
    (hf : ∀ i, f ≫ (tupleCoord i).left = firstLine false (X i))
    (hg : ∀ i, g ≫ (tupleCoord i).left = firstLine (b i) (X i)) :
    ∃ φ : BaseRing n →+* FunctionField n, Spec.map (CommRingCat.ofHom (polynomialInField n).toRingHom) ≫ g =
      Spec.map (CommRingCat.ofHom φ) ≫ f := by
  let φ := (aeval (R := ℚ) (fun i => if b i then (genericX n i)⁻¹ else genericX n i)).toRingHom
  refine ⟨φ,?_⟩
  apply first_tuple_ext
  intro i
  rw [Category.assoc,Category.assoc,hg,hf,first_line_map,first_line_map]
  have e : φ (X i) = if b i then (genericX n i)⁻¹ else genericX n i := by simp [φ]
  rw [e]
  change firstLine (b i) (genericX n i) = _
  cases hb : b i
  · rfl
  · apply (normalized_line_iff _ _ _ _ (first_value_pivot _ _) (first_value_pivot _ _)).mpr
    simp [firstValue,tuple_generic_nonzero]


omit [NeZero n] [Algebra ℚ R] in
theorem spec_ideal_bot : specIdeal (R:=R) ⊥ = ⊥ := by
  rw [specIdeal]
  change (Scheme.IdealSheafData.equivOfIsAffine.toOrderIso ⊥).map _ = _
  rw [OrderIso.map_bot,Ideal.map_bot]

omit [NeZero n] in
theorem stalk_ideal_bot (Y : Scheme.{0}) (p : Y) : stalkIdeal ⊥ p = ⊥ := by
  rw [stalkIdeal,Scheme.IdealSheafData.comap_bot,spec_ideal_bot]

theorem tuple_chart_ker (b : Fin n → Bool) (f g : fieldBase (BaseRing n) ⟶ (tupleSpace n).left)
    (hf : ∀ i, f ≫ (tupleCoord i).left = firstLine false (X i))
    (hg : ∀ i, g ≫ (tupleCoord i).left = firstLine (b i) (X i)) :
    specIdeal (f.ker.comap g) = ⊥ := by
  obtain ⟨φ,hφ⟩ := tuple_chart_overlap b f g hf hg
  apply bot_unique
  have hk : RingHom.ker (polynomialInField n).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)
  rw [←hk,spec_ideal_pullback_le,hφ]
  exact (Spec.map (CommRingCat.ofHom φ)).le_ker_comp f


theorem tuple_generic_ker (f : fieldBase (BaseRing n) ⟶ (tupleSpace n).left)
    (hf : ∀ i, f ≫ (tupleCoord i).left = firstLine false (X i)) : f.ker = ⊥ := by
  apply stalk_ideal_ext
  intro t
  rw [stalk_ideal_bot]
  let A : Type := (tupleSpace n).left.presheaf.stalk t
  let u : fieldBase A ⟶ (tupleSpace n).left := (tupleSpace n).left.fromSpecStalk t
  let : Algebra ℚ A := (Spec.preimage (u ≫ (tupleSpace n).hom)).hom.toAlgebra
  have he : specIdeal (f.ker.comap u) = ⊥ := by
    obtain ⟨b,g,φ,hg,e⟩ := tuple_chart_specialize u
    rw [←e,Scheme.IdealSheafData.comap_comp,spec_ideal_comap,tuple_chart_ker b f g hf hg,Ideal.map_bot]
  exact he


omit [NeZero n] in
theorem integral_of_dense_chart {T Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] (f : T ⟶ Y)
    [QuasiCompact f] (h : f.ker = ⊥) : AlgebraicGeometry.IsIntegral Y := by
  let : IsSchemeTheoreticallyDominant f := ⟨h⟩
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_,IsSchemeTheoreticallyDominant.isReduced f⟩
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set Y)
  rw [←f.denseRange.closure_eq]
  have ht : IsIrreducible (Set.univ : Set T) := by
    change IsIrreducible (⊤ : Set T)
    rw [←irreducibleSpace_def]
    infer_instance
  have e := ht.image f f.continuous.continuousOn
  rw [Set.image_univ] at e
  exact e.closure

theorem tuple_integral (n : ℕ) [NeZero n] : AlgebraicGeometry.IsIntegral (tupleSpace n).left := by
  obtain ⟨f,hf⟩ := first_tuple_exists false (X (R:=ℚ) (σ:=Fin n))
  let : IsProper (tupleSpace n).hom := tuple_proper n
  let : IsLocallyNoetherian (tupleSpace n).left :=
    LocallyOfFiniteType.isLocallyNoetherian (tupleSpace n).hom
  exact integral_of_dense_chart f (tuple_generic_ker f hf)


theorem line_integral : AlgebraicGeometry.IsIntegral lineSpace.left := by
  let : AlgebraicGeometry.IsIntegral (tupleSpace 1).left := tuple_integral 1
  let e : lineSpace.left ≅ (tupleSpace 1).left :=
    { hom := (tupleDiagonal 1).left
      inv := (tupleCoord (0 : Fin 1)).left
      hom_inv_id := tuple_diagonal_coord (0 : Fin 1)
      inv_hom_id := by
        apply first_tuple_ext
        intro i
        rw [Category.assoc,tuple_diagonal_coord,Category.comp_id,Category.id_comp]
        rw [Subsingleton.elim i 0] }
  let : IsIso e.inv := e.isIso_inv
  exact integral_of_dense_chart e.inv e.inv.ker_eq_bot


theorem line_stalk_dominant (t : lineSpace.left) :
    IsDominant (lineSpace.left.fromSpecStalk t) := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  let : IsDominant (stalkGeneric t ≫ lineSpace.left.fromSpecStalk t) := by
    rw [stalk_generic_base]
    exact generic_map_dominant _
  exact IsDominant.of_comp (stalkGeneric t) _

theorem line_section_nondominant (b : Bool) (x : ℚ) :
    ¬ IsDominant (firstLine b x) := by
  intro h
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  let : IsProper lineSpace.hom := projection_proper Bool
  let : IsLocallyNoetherian lineSpace.left := LocallyOfFiniteType.isLocallyNoetherian lineSpace.hom
  let : IsClosedImmersion (firstLine b x) := by
    have hs : firstLine b x ≫ lineSpace.hom = 𝟙 _ := (lineSection _ _ (first_value_pivot b x)).w
    have : IsClosedImmersion (firstLine b x ≫ lineSpace.hom) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ lineSpace.hom
  have he : IsIso (firstLine b x) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    (IsSchemeTheoreticallyDominant.of_isDominant (firstLine b x)).ker_eq_bot
  let s := firstLine b (x + 1) ≫ inv (firstLine b x)
  have hs : s = 𝟙 _ := by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  have h' : firstLine b (x + 1) = firstLine b x := by
    rw [←Category.id_comp (firstLine b x),←hs]
    exact (IsIso.comp_inv_eq _).mp rfl
  exact one_ne_zero (add_left_cancel ((first_line_injective b h').trans (add_zero x).symm))


theorem line_stalk_nonzero (t : lineSpace.left) [Algebra ℚ (lineSpace.left.presheaf.stalk t)]
    (b : Bool) (x : lineSpace.left.presheaf.stalk t)
    (h : lineSpace.left.fromSpecStalk t = firstLine b x) : x ≠ 0 ∧ x - 1 ≠ 0 := by
  let A : Type := lineSpace.left.presheaf.stalk t
  let : Algebra ℚ A := inferInstanceAs (Algebra ℚ (lineSpace.left.presheaf.stalk t))
  have hn (y : ℚ) : x ≠ algebraMap ℚ A y := by
    intro e
    have he : lineSpace.left.fromSpecStalk t =
        Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) ≫ firstLine b y := by
      rw [first_line_map,←e]
      exact h
    have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) ≫ firstLine b y) :=
      he ▸ line_stalk_dominant t
    exact line_section_nondominant b y (IsDominant.of_comp (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) _)
  exact ⟨by simpa using hn 0,sub_ne_zero.mpr (by simpa using hn 1)⟩


theorem first_diagonal_admissible (n : ℕ) [NeZero n] : firstAdmissible (tupleDiagonal n).left := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  intro t d hd
  let A : Type := lineSpace.left.presheaf.stalk t
  let f : fieldBase A ⟶ lineSpace.left := lineSpace.left.fromSpecStalk t
  let : Algebra ℚ A := (Spec.preimage (f ≫ lineSpace.hom)).hom.toAlgebra
  obtain ⟨v,b,hv,h⟩ := @normalized_projective_exists Bool A _ _ _ f
  let x := v (!b)
  have he : f = firstLine b x := by
    apply h.trans
    apply normalized_projective_congr
    intro j
    rw [first_value_pivot,mul_one]
    cases b <;> cases j <;> simp [firstValue,x] at hv ⊢ <;> assumption
  obtain ⟨hx,hx'⟩ := line_stalk_nonzero t b x he
  have hm (i : Fin n) : (f ≫ (tupleDiagonal n).left) ≫ (tupleCoord i).left = firstLine b x := by
    rw [Category.assoc,tuple_diagonal_coord,Category.comp_id,he]
  obtain ⟨ha,hc,ho,_⟩ := first_affine_ideals _ b (fun _ => x) hm
  have hp : ∀ e, e ≠ .diagonal → ∃ g : A, g ≠ 0 ∧
      specIdeal ((tupleCenter n e).comap (f ≫ (tupleDiagonal n).left)) = Ideal.span {g} := by
    intro e hde
    have hA : ∃ g : A, g ≠ 0 ∧
        specIdeal ((tupleCenter n (firstMark b)).comap (f ≫ (tupleDiagonal n).left)) = Ideal.span {g} :=
      ⟨x,hx,ha.trans (coordinate_principal _ 0 (fun _ => dvd_refl _))⟩
    have hO : ∃ g : A, g ≠ 0 ∧
        specIdeal ((tupleCenter n (firstOther b)).comap (f ≫ (tupleDiagonal n).left)) = Ideal.span {g} :=
      ⟨1,one_ne_zero,ho.trans (by simp)⟩
    cases e
    · cases b
      · exact hA
      · exact hO
    · cases b
      · exact hO
      · exact hA
    · exact ⟨x-1,hx',hc.trans (coordinate_principal _ 0 (fun _ => dvd_refl _))⟩
    · exact False.elim (hde rfl)
  obtain ⟨g,hg,he'⟩ := hp d hd
  refine ⟨g,hg,?_⟩
  rw [stalkIdeal,←Scheme.IdealSheafData.comap_comp]
  exact he'


theorem first_diagonal_lift {B : Scheme.{0}} {π : B ⟶ (tupleSpace n).left}
    [IsSeparated π] (hπ : FirstUniversal π) :
    ∃ δ : lineSpace.left ⟶ B, IsClosedImmersion δ ∧ δ ≫ π = (tupleDiagonal n).left := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  obtain ⟨δ,hδ⟩ := hπ.lift _ (first_diagonal_admissible n)
  let : IsClosedImmersion (δ ≫ π) := hδ.symm ▸ tuple_diagonal_closed
  exact ⟨δ,IsClosedImmersion.of_comp δ π,hδ⟩

theorem double_model_direct {B W : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral W] [CharZero W.functionField] (hn : 2 ≤ n)
    {π : B ⟶ (tupleSpace n).left} [IsSeparated π] (hπ : FirstUniversal π)
    (h : ∀ δ : lineSpace.left ⟶ B, IsClosedImmersion δ → δ ≫ π = (tupleDiagonal n).left →
      ∃ q : W ⟶ B, IsDominant q ∧ QuasiCompact q ∧ SecondUniversal δ.ker q) :
    ∃ (δ : lineSpace.left ⟶ B) (q : W ⟶ B), δ ≫ π = (tupleDiagonal n).left ∧
      SecondUniversal δ.ker q ∧
      ∃ e : scheme n ≅ W, e.hom ≫ q ≫ π = (graphTuple n).left ∧
        e.inv ≫ (graphTuple n).left = q ≫ π := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  obtain ⟨δ,hc,hδ⟩ := first_diagonal_lift hπ
  obtain ⟨q,hd,hq,h₂⟩ := h δ hc hδ
  exact ⟨δ,q,hδ,h₂,double_model_iso hn hπ δ hδ h₂⟩

end SelmerRank.HigherRecord
