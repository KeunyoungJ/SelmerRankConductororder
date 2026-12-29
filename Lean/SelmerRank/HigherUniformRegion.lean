import SelmerRank.RealExpProjection

/-! A single graph describes all members of a family of real
projections. The index only selects a parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace SelmerRank.HigherSiegel

def UniformRegion {T X : Type} [AddCommGroup X] [Module ℝ X] (U : T → Set X) : Prop :=
  ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × X) × (Fin n → ℝ)) → Prop, RealExpRegion _ F ∧
    ∀ t, ∃ p, U t = {x | ∃ v, F ((p,x),v)}

namespace UniformRegion
variable {T T' X Y P V : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {U : T → Set X}

theorem of_graph (F : (P × X) × V → Prop) (hF : RealExpRegion _ F)
    (h : ∀ t, ∃ p, U t = {x | ∃ v, F ((p,x),v)}) : UniformRegion U := by
  let e := (Module.finBasis ℝ P).equivFun.symm
  let f := (Module.finBasis ℝ V).equivFun.symm
  let l := (e.toLinearMap.prodMap (LinearMap.id (R:=ℝ) (M:=X))).prodMap f.toLinearMap
  refine ⟨_,_,_,hF.comp l,fun t => ?_⟩
  obtain ⟨p,hp⟩ := h t
  refine ⟨e.symm p,?_⟩
  rw [hp]
  ext x
  change (∃ v, F ((p,x),v)) ↔ ∃ v, F ((e (e.symm p),x),f v)
  rw [e.apply_symm_apply]
  exact ⟨fun ⟨v,hv⟩ => ⟨f.symm v,by rw [f.apply_symm_apply]; exact hv⟩,fun ⟨v,hv⟩ => ⟨_,hv⟩⟩

theorem reindex (h : UniformRegion U) (f : T' → T) : UniformRegion (fun t => U (f t)) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  exact ⟨m,n,F,hF,fun t => h (f t)⟩

theorem preimage (h : UniformRegion U) (l : Y →ₗ[ℝ] X) :
    UniformRegion (fun t => l ⁻¹' U t) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  refine ⟨m,n,_,hF.comp ((LinearMap.id.prodMap l).prodMap LinearMap.id),fun t => ?_⟩
  obtain ⟨p,hp⟩ := h t
  exact ⟨p,by change l ⁻¹' U t = _; rw [hp]; rfl⟩

theorem measurable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {U : T → Set X} (h : UniformRegion U) (t : T) :
    MeasurableSet (U t) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  obtain ⟨p,hp⟩ := h t
  rw [hp]
  exact RealExpRegion.sigmaMeasurable (RealExpRegion.sigmaPreimage
    (f:=fun x => (p,x)) (by fun_prop) hF.sigmaCompact_projection)


variable {T X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {U V : T → Set X}

theorem combine (hU : UniformRegion U) (hV : UniformRegion V) (b : Bool) :
    UniformRegion (fun t => if b then U t ∩ V t else U t ∪ V t) := by
  obtain ⟨m,n,F,hF,hU⟩ := hU
  obtain ⟨k,l,G,hG,hV⟩ := hV
  let A := (Fin m → ℝ) × (Fin k → ℝ)
  let B := (Fin n → ℝ) × (Fin l → ℝ)
  let f : (A × X) × B →ₗ[ℝ] _ := ((LinearMap.fst ℝ _ _).prodMap LinearMap.id).prodMap (LinearMap.fst ℝ _ _)
  let g : (A × X) × B →ₗ[ℝ] _ := ((LinearMap.snd ℝ _ _).prodMap LinearMap.id).prodMap (LinearMap.snd ℝ _ _)
  cases b
  · refine of_graph _ ((hF.comp f).not.and (hG.comp g).not).not (fun t => ?_)
    obtain ⟨p,hp⟩ := hU t
    obtain ⟨q,hq⟩ := hV t
    refine ⟨(p,q),?_⟩
    simp only [Bool.false_eq_true,ite_false,hp,hq]
    ext x
    change (∃ u, F ((p,x),u)) ∨ (∃ v, G ((q,x),v)) ↔
      ∃ z : B, ¬ (¬ F ((p,x),z.1) ∧ ¬ G ((q,x),z.2))
    simp only [not_and_or,not_not]
    exact ⟨fun h => h.elim (fun ⟨u,hu⟩ => ⟨(u,0),Or.inl hu⟩)
      (fun ⟨v,hv⟩ => ⟨(0,v),Or.inr hv⟩),fun ⟨z,h⟩ => h.imp (fun hu => ⟨_,hu⟩) (fun hv => ⟨_,hv⟩)⟩
  · refine of_graph _ ((hF.comp f).and (hG.comp g)) (fun t => ?_)
    obtain ⟨p,hp⟩ := hU t
    obtain ⟨q,hq⟩ := hV t
    refine ⟨(p,q),?_⟩
    simp only [ite_true,hp,hq]
    ext x
    exact ⟨fun ⟨⟨u,hu⟩,⟨v,hv⟩⟩ => ⟨(u,v),hu,hv⟩,fun ⟨z,hu,hv⟩ => ⟨⟨z.1,hu⟩,⟨z.2,hv⟩⟩⟩

theorem inter (hU : UniformRegion U) (hV : UniformRegion V) :
    UniformRegion (fun t => U t ∩ V t) := combine hU hV true

theorem union (hU : UniformRegion U) (hV : UniformRegion V) :
    UniformRegion (fun t => U t ∪ V t) := combine hU hV false

theorem guard (h : UniformRegion U) (c : T → Prop) :
    UniformRegion (fun t => if c t then U t else ∅) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  let A := ℝ × (Fin m → ℝ)
  let f : (A × X) × (Fin n → ℝ) →ₗ[ℝ] _ :=
    ((LinearMap.snd ℝ _ _).prodMap LinearMap.id).prodMap LinearMap.id
  let g : (A × X) × (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ _ _).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _))
  refine of_graph _ ((hF.comp f).and (RealExpRegion.eq (RealExpScalar.linear g)
    (RealExpScalar.const 1))) (fun t => ?_)
  obtain ⟨p,hp⟩ := h t
  refine ⟨(if c t then 1 else 0,p),?_⟩
  ext x
  by_cases ht : c t
  · simp [ht,hp,f,g]
  · simp [ht,g]

theorem fst_image [FiniteDimensional ℝ Y] {A : T → Set (X × Y)} (h : UniformRegion A) :
    UniformRegion (fun t => Prod.fst '' A t) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  let l : ((Fin m → ℝ) × X) × (Y × (Fin n → ℝ)) →ₗ[ℝ] ((Fin m → ℝ) × (X × Y)) × (Fin n → ℝ) :=
    ⟨⟨fun z => ((z.1.1,z.1.2,z.2.1),z.2.2),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine of_graph _ (hF.comp l) (fun t => ?_)
  obtain ⟨p,hp⟩ := h t
  refine ⟨p,?_⟩
  rw [hp]
  ext x
  exact ⟨by rintro ⟨⟨x,y⟩,⟨v,hv⟩,rfl⟩; exact ⟨(y,v),hv⟩,fun ⟨z,hz⟩ => ⟨(x,z.1),⟨z.2,hz⟩,rfl⟩⟩

end UniformRegion
end SelmerRank.HigherSiegel
