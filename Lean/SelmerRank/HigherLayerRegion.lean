import SelmerRank.HigherUniformRegion
import SelmerRank.HigherLayers

/-! Multiplicity layers for a finite collection of distinct quotient
elements, using representatives before taking the projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel.UniformRegion
variable {T X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem all {I : Type} [Fintype I] (A : T → I → Set X)
    (h : ∀ i, UniformRegion (fun t => A t i)) : UniformRegion (fun t => ⋂ i, A t i) := by
  have hf (s : Finset I) : UniformRegion (fun t => ⋂ i ∈ s, A t i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,0,fun _ => True,RealExpRegion.truth,fun t => ⟨0,?_⟩⟩
      ext x
      simp
    | @insert i s hi ih =>
      simpa only [Finset.set_biInter_insert] using (h i).inter ih
  simpa only [Finset.mem_univ,iInter_true] using hf Finset.univ

theorem cut_image [FiniteDimensional ℝ Y]
    {A : T → Set (X × Y)} {B : T → Set Y}
    (hA : UniformRegion A) (hB : UniformRegion B) :
    UniformRegion (fun t => {x | ∃ y ∈ B t, (x,y) ∈ A t}) := by
  have h := (hA.inter (hB.preimage (LinearMap.snd ℝ X Y))).fst_image
  convert h using 1
  funext t
  ext x
  exact ⟨fun ⟨y,hy,hxy⟩ => ⟨(x,y),⟨hxy,hy⟩,rfl⟩,by rintro ⟨⟨x,y⟩,⟨hxy,hy⟩,rfl⟩; exact ⟨y,hy,hxy⟩⟩

theorem layers [FiniteDimensional ℝ Y]
    {A : T → Set (X × Y)} {B : T → Set (Y × Y)}
    (hA : UniformRegion A) (hB : UniformRegion B) (d : ℕ) :
    UniformRegion (fun t => {x | ∃ w : Fin d → Y, (∀ i, (x,w i) ∈ A t) ∧
      ∀ i j, i ≠ j → (w i,w j) ∈ B t}) := by
  let L (i : Fin d) : X × (Fin d → Y) →ₗ[ℝ] X × Y := LinearMap.id.prodMap (LinearMap.proj i)
  let M (i j : Fin d) : X × (Fin d → Y) →ₗ[ℝ] Y × Y :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp (LinearMap.snd ℝ _ _)
  let D := fun t i j => if i = j then Set.univ else M i j ⁻¹' B t
  have hD (i j) : UniformRegion (fun t => D t i j) := by
    by_cases he : i = j
    · refine ⟨0,0,fun _ => True,RealExpRegion.truth,fun t => ⟨0,?_⟩⟩
      ext x
      simp [D,he]
    · simpa [D,he] using hB.preimage (M i j)
  have h₁ := all (fun t i => L i ⁻¹' A t) (fun i => hA.preimage (L i))
  have h₂ := all (fun t i => ⋂ j, D t i j) (fun i => all (fun t j => D t i j) (hD i))
  convert (h₁.inter h₂).fst_image using 1
  funext t
  ext x
  simp only [mem_ofPred_eq,mem_image,mem_inter_iff,mem_iInter,mem_preimage,Prod.exists]
  constructor
  · rintro ⟨w,hw,hd⟩
    refine ⟨x,w,⟨hw,fun i j => ?_⟩,rfl⟩
    by_cases he : i = j
    · simp [D,he]
    · rw [show D t i j = _ from ite_eq_right he]
      exact hd i j he
  · rintro ⟨x,w,⟨hw,hd⟩,rfl⟩
    refine ⟨w,hw,fun i j he => ?_⟩
    have hh := hd i j
    rw [show D t i j = _ from ite_eq_right he] at hh
    exact hh


theorem layer_image {G : Type} [FiniteDimensional ℝ Y]
    {A : T → Set (X × Y)} {B : T → Set (Y × Y)}
    (hA : UniformRegion A) (hB : UniformRegion B)
    (φ : T → Y → G)
    (h : ∀ t x a b, (x,a) ∈ A t → (x,b) ∈ A t → ((a,b) ∈ B t ↔ φ t a ≠ φ t b))
    (d : ℕ) :
    UniformRegion (fun t => {x | (d:ℕ∞) ≤ (φ t '' {w | (x,w) ∈ A t}).encard}) := by
  convert layers hA hB d using 1
  funext t
  ext x
  rw [mem_ofPred_eq,mem_ofPred_eq,Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨f,hf,hi⟩
    choose w hw he using hf
    exact ⟨w,hw,fun i j hij => (h t x _ _ (hw i) (hw j)).mpr
      (by rw [he,he]; exact hi.ne hij)⟩
  · rintro ⟨w,hw,hd⟩
    refine ⟨fun i => φ t (w i),fun i => ⟨w i,hw i,rfl⟩,fun i j he => ?_⟩
    by_contra hij
    exact (h t x _ _ (hw i) (hw j)).mp (hd i j hij) he

theorem linear_image {ι : Type} [Fintype ι] {U : T → Set (ι → ℝ)}
    (h : UniformRegion U) (L : T → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    UniformRegion (fun t => L t '' U t) := by
  obtain ⟨m,n,F,hF,h⟩ := h
  let A := (Fin m → ℝ) × Matrix ι ι ℝ
  let B := (Fin n → ℝ) × (ι → ℝ)
  let E := (A × (ι → ℝ)) × B
  let f : E →ₗ[ℝ] ((Fin m → ℝ) × (ι → ℝ)) × (Fin n → ℝ) :=
    ⟨⟨fun z => ((z.1.1.1,z.2.2),z.2.1),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let p (i : ι) : E →ₗ[ℝ] ℝ := ⟨⟨fun z => z.1.2 i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let q (i j : ι) : E →ₗ[ℝ] ℝ := ⟨⟨fun z => z.1.1.2 i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let r (j : ι) : E →ₗ[ℝ] ℝ := ⟨⟨fun z => z.2.2 j,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have he : RealExpRegion E (fun z => ∀ i, p i z = ∑ j, q i j z * r j z) :=
    RealExpRegion.all _ fun i => RealExpRegion.eq (RealExpScalar.linear (p i))
      (RealExpScalar.sum _ _ (fun j _ => (RealExpScalar.linear (q i j)).mul (RealExpScalar.linear (r j))))
  refine of_graph _ ((hF.comp f).and he) (fun t => ?_)
  obtain ⟨u,hu⟩ := h t
  refine ⟨(u,(L t).toMatrix'),?_⟩
  rw [hu]
  ext x
  change (∃ y, (∃ v, F ((u,y),v)) ∧ L t y = x) ↔
    ∃ z : B, F ((u,z.2),z.1) ∧ ∀ i, x i = ∑ j, (L t).toMatrix' i j * z.2 j
  have hL (y : ι → ℝ) (i : ι) : (L t y) i = ∑ j, (L t).toMatrix' i j * y j := by
    exact congrFun (LinearMap.toMatrix'_mulVec _ _).symm i
  exact ⟨by rintro ⟨y,⟨v,hv⟩,rfl⟩; exact ⟨(v,y),hv,hL y⟩,
    fun ⟨z,hz,he⟩ => ⟨z.2,⟨z.1,hz⟩,funext fun i => (hL _ i).trans (he i).symm⟩⟩

end SelmerRank.HigherSiegel.UniformRegion
