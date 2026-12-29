import SelmerRank.HigherTupleIntegral

/-! Conversion between stalk generators and affine Cartier generators
for pullbacks from a locally Noetherian target. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Scheme.IdealSheafData Conductor.Diagonal Conductor.Diagonal.Graph
variable {T Y : Scheme.{0}}

def affineCartier (I : T.IdealSheafData) : Prop :=
  ∀ t : T, ∃ U : T.affineOpens, t ∈ U.1 ∧
    ∃ a : Γ(T,U.1), a ∈ nonZeroDivisors _ ∧ I.ideal U = Ideal.span {a}

theorem affine_cartier_stalk [AlgebraicGeometry.IsIntegral T] {I : T.IdealSheafData}
    (h : affineCartier I) : stalkPrincipal I := by
  intro t
  obtain ⟨U,ht,a,ha,he⟩ := h t
  let : Nonempty U.1 := ⟨⟨t,ht⟩⟩
  let : IsDomain Γ(T,U.1) := IsIntegral.component_integral U.1
  refine ⟨_,(map_ne_zero_iff _ (germ_injective_of_isIntegral T t ht)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ha),?_⟩
  rw [stalk_ideal_open I U t ht,he,Ideal.map_span,Set.image_singleton]

theorem affine_ideal_pullback (f : T ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.1 V.1 h).hom := by
  apply V.2.ideal_ext_iff.mpr
  intro t ht
  rw [←stalk_ideal_open _ V t ht,stalk_ideal_pullback,stalk_ideal_open I U (f t) (h ht),
    Ideal.map_map,Ideal.map_map,←CommRingCat.hom_comp,←CommRingCat.hom_comp]
  congr 2
  rw [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
  exact Scheme.Hom.germ_stalkMap f U.1 t (h ht)


theorem affine_ideal_fg [IsLocallyNoetherian Y] (f : T ⟶ Y) (I : Y.IdealSheafData) (t : T) :
    ∃ V : T.affineOpens, t ∈ V.1 ∧ ((I.comap f).ideal V).FG := by
  obtain ⟨_,⟨U,hU,rfl⟩,ht,_⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f t)) isOpen_univ
  obtain ⟨_,⟨V,hV,rfl⟩,ht',h⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open ht (f ⁻¹ᵁ U).2
  let u : Y.affineOpens := ⟨U,hU⟩
  let v : T.affineOpens := ⟨V,hV⟩
  let : IsNoetherianRing Γ(Y,U) := IsLocallyNoetherian.component_noetherian u
  refine ⟨v,ht',?_⟩
  rw [affine_ideal_pullback f I u v h]
  exact Ideal.FG.map (IsNoetherian.noetherian (I.ideal u)) _

theorem affine_cartier_sections [AlgebraicGeometry.IsIntegral T] (I : T.IdealSheafData)
    (t : T) (U : T.affineOpens) (ht : t ∈ U.1) {m : ℕ} (v : Fin m → Γ(T,U.1))
    (hv : Ideal.span (Set.range v) = I.ideal U)
    (j : Fin m) (hj : (T.presheaf.germ U.1 t ht).hom (v j) ≠ 0)
    (hc : ∀ a, (T.presheaf.germ U.1 t ht).hom (v j) ∣ (T.presheaf.germ U.1 t ht).hom (v a)) :
    ∃ V : T.affineOpens, t ∈ V.1 ∧
      ∃ a : Γ(T,V.1), a ∈ nonZeroDivisors _ ∧ I.ideal V = Ideal.span {a} := by
  choose c hc using hc
  choose W hxW b hb using fun i => T.presheaf.exists_germ_eq (c i)
  let E := Finset.univ.inf W ⊓ U.1
  have hE : t ∈ E := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_finset_inf]
    exact ⟨by simpa using hxW, ht⟩
  obtain ⟨_,⟨V,hV,rfl⟩,htV,hVE⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open hE E.2
  let A : T.affineOpens := ⟨V,hV⟩
  have hVU : A ≤ U := hVE.trans inf_le_right
  have hVW (i : Fin m) : V ≤ W i := hVE.trans
    (inf_le_left.trans (Finset.inf_le (f := W) (Finset.mem_univ i)))
  have hVU' : V ≤ U.1 := hVU
  let r := (T.presheaf.map (homOfLE hVU').op).hom
  let g := (T.presheaf.germ V t htV).hom
  have hr (i) : g (r (v i)) = (T.presheaf.germ U.1 t ht).hom (v i) :=
    T.presheaf.germ_res_apply _ _ _ _
  let : Nonempty V := ⟨⟨t,htV⟩⟩
  let : IsDomain Γ(T,V) := IsIntegral.component_integral V
  refine ⟨A,htV,r (v j),mem_nonZeroDivisors_iff_ne_zero.mpr ?_,?_⟩
  · intro h
    exact hj ((hr j).symm.trans (by rw [h,map_zero]))
  rw [←I.map_ideal hVU,←hv,Ideal.map_span,←Set.range_comp]
  apply coordinate_principal
  intro i
  let d := (T.presheaf.map (homOfLE (hVW i)).op).hom (b i)
  refine ⟨d,(germ_injective_of_isIntegral T t htV) ?_⟩
  change g (r (v i)) = g (r (v j) * d)
  rw [map_mul,hr,hr,hc]
  have hd : g d = c i := (T.presheaf.germ_res_apply _ _ _ _).trans (hb i)
  rw [hd]


theorem affine_cartier_of_stalk [AlgebraicGeometry.IsIntegral T] (I : T.IdealSheafData)
    (h : stalkPrincipal I) (hfg : ∀ t : T, ∃ V : T.affineOpens, t ∈ V.1 ∧ (I.ideal V).FG) :
    affineCartier I := by
  intro t
  obtain ⟨U,ht,hU⟩ := hfg t
  obtain ⟨m,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hU
  obtain ⟨a,ha,he⟩ := h t
  rw [stalk_ideal_open I U t ht,←hv,Ideal.map_span,←Set.range_comp] at he
  obtain ⟨j,hj,hc⟩ := principal_pivot _ a ha he
  exact affine_cartier_sections I t U ht v hv j hj hc

theorem affine_cartier_pullback [AlgebraicGeometry.IsIntegral T] [IsLocallyNoetherian Y]
    (f : T ⟶ Y) (I : Y.IdealSheafData) :
    affineCartier (I.comap f) ↔ stalkPrincipal (I.comap f) :=
  ⟨affine_cartier_stalk,fun h => affine_cartier_of_stalk _ h (affine_ideal_fg f I)⟩


theorem principal_product_factor {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (I J : Ideal R) (g : R) (hg : g ≠ 0) (e : I * J = Ideal.span {g}) :
    ∃ a : R, a ≠ 0 ∧ I = Ideal.span {a} := by
  have h : ∃ a ∈ I, ∃ b ∈ J, ∃ c : R, IsUnit c ∧ a * b = g * c := by
    by_contra hn
    have h : I * J ≤ Ideal.span {g} * IsLocalRing.maximalIdeal R := by
      apply Ideal.mul_le.mpr
      intro a ha b hb
      have h' : a * b ∈ Ideal.span {g} := e ▸ Ideal.mul_mem_mul ha hb
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp h'
      rw [hc]
      apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g))
      exact fun hu => hn ⟨a,ha,b,hb,c,hu,hc⟩
    rw [e] at h
    have h' := (Ideal.span_singleton_mul_right_mono hg).mp
      ((mul_one (Ideal.span {g})).le.trans h)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (by rw [←Ideal.one_eq_top]; exact h'))
  obtain ⟨a,ha,b,hb,c,hc,he⟩ := h
  have hab := mul_ne_zero hg hc.ne_zero
  rw [←he] at hab
  refine ⟨a,left_ne_zero_of_mul hab,le_antisymm ?_ (by rw [Ideal.span_le,Set.singleton_subset_iff]; exact ha)⟩
  intro x hx
  apply Ideal.mem_span_singleton.mpr
  have h' : x * b ∈ Ideal.span {g} := e ▸ Ideal.mul_mem_mul hx hb
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp h'
  obtain ⟨u,hu⟩ := hc.exists_right_inv
  refine ⟨d * u,mul_right_cancel₀ (right_ne_zero_of_mul hab) ?_⟩
  calc
    x * b = g * d := hd
    _ = (g * c) * (d * u) := by rw [mul_mul_mul_comm,hu,mul_one]
    _ = a * (d * u) * b := by rw [←he,mul_right_comm]


theorem stalk_principal_factor [AlgebraicGeometry.IsIntegral T] {I J : T.IdealSheafData}
    (h : stalkPrincipal (I * J)) : stalkPrincipal I := by
  intro t
  obtain ⟨g,hg,he⟩ := h t
  rw [stalk_ideal_mul] at he
  exact principal_product_factor _ _ g hg he


theorem first_admissible_iff {n : ℕ} [AlgebraicGeometry.IsIntegral T]
    (f : T ⟶ (tupleSpace n).left) :
    firstAdmissible f ↔ stalkPrincipal ((firstCenters n).comap f) := by
  refine ⟨first_centers_principal,fun h => ?_⟩
  rw [firstCenters,ideal_comap_mul,ideal_comap_mul] at h
  intro t d hd
  cases d
  · exact stalk_principal_factor (stalk_principal_factor h) t
  · have e := stalk_principal_factor h
    rw [mul_comm] at e
    exact stalk_principal_factor e t
  · rw [mul_comm] at h
    exact stalk_principal_factor h t
  · exact False.elim (hd rfl)


structure CartierUniversal (I : Y.IdealSheafData) (π : T ⟶ Y) : Prop where
  isCartier : affineCartier (I.comap π)
  universal : ∀ {Z : Scheme.{0}} (f : Z ⟶ Y), affineCartier (I.comap f) →
    ∃! g : Z ⟶ T, g ≫ π = f

theorem cartier_first_universal {n : ℕ} [AlgebraicGeometry.IsIntegral T]
    {π : T ⟶ (tupleSpace n).left} (h : CartierUniversal (firstCenters n) π) :
    FirstUniversal π := by
  let : IsProper (tupleSpace n).hom := tuple_proper n
  let : IsLocallyNoetherian (tupleSpace n).left :=
    LocallyOfFiniteType.isLocallyNoetherian (tupleSpace n).hom
  refine ⟨(first_admissible_iff π).mpr (affine_cartier_stalk h.isCartier),?_,?_⟩
  · intro Z _ f hf
    have hc := (affine_cartier_pullback f (firstCenters n)).mpr ((first_admissible_iff f).mp hf)
    exact (h.universal f hc).exists
  · intro Z _ f g hf he
    have hc := (affine_cartier_pullback (f ≫ π) (firstCenters n)).mpr
      ((first_admissible_iff _).mp hf)
    exact (h.universal _ hc).unique rfl he.symm

theorem cartier_second_universal [AlgebraicGeometry.IsIntegral T] [IsLocallyNoetherian Y]
    {I : Y.IdealSheafData} {q : T ⟶ Y} (h : CartierUniversal I q) :
    SecondUniversal I q := by
  refine ⟨affine_cartier_stalk h.isCartier,?_,?_⟩
  · intro Z _ f hf
    exact (h.universal f ((affine_cartier_pullback f I).mpr hf)).exists
  · intro Z _ f g hf he
    exact (h.universal _ ((affine_cartier_pullback (f ≫ q) I).mpr hf)).unique rfl he.symm

end SelmerRank.HigherRecord
