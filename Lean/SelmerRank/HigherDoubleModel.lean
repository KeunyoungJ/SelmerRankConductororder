import SelmerRank.HigherFirstDiagonal

/-! Comparison with the second blowup by cancelling the marked
ideal. Both universal properties are restricted to admissible sources. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} [NeZero n] {B T W : Scheme.{0}}

def stalkPrincipal (I : T.IdealSheafData) : Prop :=
  ∀ t : T, ∃ g : T.presheaf.stalk t, g ≠ 0 ∧ stalkIdeal I t = Ideal.span {g}

theorem stalk_principal_mul [AlgebraicGeometry.IsIntegral T] {I J : T.IdealSheafData}
    (hI : stalkPrincipal I) (hJ : stalkPrincipal J) : stalkPrincipal (I * J) := by
  intro t
  obtain ⟨a,ha,ea⟩ := hI t
  obtain ⟨b,hb,eb⟩ := hJ t
  refine ⟨a * b,mul_ne_zero ha hb,?_⟩
  rw [stalk_ideal_mul,ea,eb,Ideal.span_singleton_mul_span_singleton]

theorem stalk_principal_cancel [AlgebraicGeometry.IsIntegral T] {I J : T.IdealSheafData}
    (hI : stalkPrincipal I) (h : stalkPrincipal (I * J)) : stalkPrincipal J := by
  intro t
  obtain ⟨a,ha,ea⟩ := hI t
  obtain ⟨g,hg,eg⟩ := h t
  rw [stalk_ideal_mul,ea] at eg
  have hd : a ∣ g := Ideal.mem_span_singleton.mp
    (Ideal.mul_le_left (eg.symm ▸ Ideal.subset_span (Set.mem_singleton g)))
  obtain ⟨b,rfl⟩ := hd
  refine ⟨b,right_ne_zero_of_mul hg, (Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [eg,Ideal.span_singleton_mul_span_singleton]

omit [NeZero n] in
theorem first_centers_principal [AlgebraicGeometry.IsIntegral T] {ρ : T ⟶ (tupleSpace n).left}
    (h : firstAdmissible ρ) : stalkPrincipal ((firstCenters n).comap ρ) := by
  rw [firstCenters,ideal_comap_mul,ideal_comap_mul]
  exact stalk_principal_mul (stalk_principal_mul (fun t => h t .zero (by simp))
    (fun t => h t .pole (by simp))) (fun t => h t .one (by simp))


omit [NeZero n] in
theorem first_pullback_product {π : B ⟶ (tupleSpace n).left} (J : B.IdealSheafData)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * J)
    (f : T ⟶ B) :
    (tupleCenter n .diagonal).comap (f ≫ π) = (firstCenters n).comap (f ≫ π) * J.comap f := by
  rw [Scheme.IdealSheafData.comap_comp,h,ideal_comap_mul,Scheme.IdealSheafData.comap_comp]

omit [NeZero n] in
theorem first_pullback_principal [AlgebraicGeometry.IsIntegral T]
    {π : B ⟶ (tupleSpace n).left} (J : B.IdealSheafData)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * J)
    (f : T ⟶ B) (hp : principalCenters (f ≫ π)) : stalkPrincipal (J.comap f) := by
  apply stalk_principal_cancel (first_centers_principal (fun t d _ => hp t d))
  rw [←first_pullback_product J h]
  exact fun t => hp t .diagonal

omit [NeZero n] in
theorem first_pullback_centers [AlgebraicGeometry.IsIntegral T]
    {π : B ⟶ (tupleSpace n).left} (J : B.IdealSheafData)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * J)
    (f : T ⟶ B) (hm : firstAdmissible (f ≫ π)) (hp : stalkPrincipal (J.comap f)) :
    principalCenters (f ≫ π) := by
  intro t d
  by_cases hd : d = .diagonal
  · subst d
    rw [first_pullback_product J h]
    exact stalk_principal_mul (first_centers_principal hm) hp t
  exact hm t d hd

structure SecondUniversal (J : B.IdealSheafData) (q : W ⟶ B) : Prop where
  principal : stalkPrincipal (J.comap q)
  lift : ∀ {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] (f : T ⟶ B),
    stalkPrincipal (J.comap f) → ∃ g : T ⟶ W, g ≫ q = f
  unique : ∀ {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] (f g : T ⟶ W),
    stalkPrincipal (J.comap (f ≫ q)) → f ≫ q = g ≫ q → f = g


omit [NeZero n] in
theorem dominant_stalk_injective [AlgebraicGeometry.IsIntegral T]
    [AlgebraicGeometry.IsIntegral B] (q : T ⟶ B) [IsDominant q] [QuasiCompact q] (t : T) :
    Function.Injective (q.stalkMap t).hom := by
  let : IsSchemeTheoreticallyDominant q :=
    (isSchemeTheoreticallyDominant_iff_isDominant q).mpr inferInstance
  obtain ⟨_,⟨U,hU,rfl⟩,ht,_⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (q t)) isOpen_univ
  apply hU.stalkMap_injective q t ht
  intro a ha
  rw [Scheme.Hom.germ_stalkMap_apply] at ha
  have e : a = 0 := by
    apply q.app_injective U
    apply germ_injective_of_isIntegral T t ht
    simpa using ha
  rw [e,map_zero]

omit [NeZero n] in
theorem first_admissible_dominant [AlgebraicGeometry.IsIntegral T]
    [AlgebraicGeometry.IsIntegral B] (q : T ⟶ B) [IsDominant q] [QuasiCompact q]
    {π : B ⟶ (tupleSpace n).left} (hp : firstAdmissible π) : firstAdmissible (q ≫ π) := by
  intro t d hd
  obtain ⟨g,hg,he⟩ := hp (q t) d hd
  refine ⟨(q.stalkMap t).hom g,(map_ne_zero_iff _ (dominant_stalk_injective q t)).mpr hg,?_⟩
  rw [Scheme.IdealSheafData.comap_comp,stalk_ideal_pullback,he,Ideal.map_span,Set.image_singleton]


theorem double_graph_lift [AlgebraicGeometry.IsIntegral (scheme n)]
    {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    {J : B.IdealSheafData} {q : W ⟶ B} (hq : SecondUniversal J q)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * J) :
    ∃ f : scheme n ⟶ W, f ≫ q ≫ π = (graphTuple n).left := by
  let : AlgebraicGeometry.IsIntegral (Over.mk (toSpec n)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (scheme n))
  have hp := graph_principal_centers n
  obtain ⟨g,hg⟩ := hπ.lift (graphTuple n).left (fun t d _ => hp t d)
  have hj := first_pullback_principal J h g (by rw [hg]; exact hp)
  obtain ⟨f,hf⟩ := hq.lift g hj
  exact ⟨f,by rw [←Category.assoc,hf,hg]⟩

omit [NeZero n] in
theorem double_rigidity [AlgebraicGeometry.IsIntegral W]
    {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    {J : B.IdealSheafData} {q : W ⟶ B} (hq : SecondUniversal J q)
    (hm : firstAdmissible (q ≫ π)) (e : W ⟶ W) (he : e ≫ q ≫ π = q ≫ π) :
    e = 𝟙 W := by
  have h : q = e ≫ q := hπ.unique _ _ hm (by rw [Category.assoc,he])
  symm
  apply hq.unique
  · rw [Category.id_comp]
    exact hq.principal
  · rw [Category.id_comp]
    exact h


theorem double_model_iso [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral W]
    [AlgebraicGeometry.IsIntegral lineSpace.left] [CharZero W.functionField] (hn : 2 ≤ n)
    {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    (δ : lineSpace.left ⟶ B) [IsClosedImmersion δ] (hδ : δ ≫ π = (tupleDiagonal n).left)
    {q : W ⟶ B} [IsDominant q] [QuasiCompact q] (hq : SecondUniversal δ.ker q) :
    ∃ e : scheme n ≅ W, e.hom ≫ q ≫ π = (graphTuple n).left ∧
      e.inv ≫ (graphTuple n).left = q ≫ π := by
  let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
  have h := first_global_product hπ δ hδ
  have hm := first_admissible_dominant q hπ.principal
  obtain ⟨f,hf⟩ := double_graph_lift hπ hq h
  exact principal_model_iso (q ≫ π) hn (first_pullback_centers _ h q hm hq.principal)
    f hf (double_rigidity hπ hq hm)

end SelmerRank.HigherRecord
