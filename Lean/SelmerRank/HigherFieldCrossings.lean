import SelmerRank.HigherFieldBlowup

/-! Étale crossing coordinates on the base-changed graph, with
the same index set and the actual hyperplanes over the number field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def fieldCrossings (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ x : fieldGraph K n, ∃ (V : Scheme.{0}) (j : V ⟶ fieldGraph K n)
    (e : V ⟶ fieldAffine K n) (I : Finset (Fin n)) (v : V),
    IsOpenImmersion j ∧ Etale e ∧ j v = x ∧
      e ≫ pivotBase K n = j ≫ pullback.snd _ _ ∧
      (∀ i ∈ I, X i ∈ (e v).asIdeal) ∧
      j ⁻¹' fieldFullSupport K n = e ⁻¹' PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}

theorem field_coordinate_mem (p : fieldAffine K n) (i : Fin n) :
    X i ∈ (pivotProjection K n p).asIdeal ↔ X i ∈ p.asIdeal := by
  change algebraMap (BaseRing n) (MvPolynomial (Fin n) K) (X i) ∈ p.asIdeal ↔ _
  simp

theorem field_coordinate_locus (p : fieldAffine K n) (I : Finset (Fin n)) :
    pivotProjection K n p ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i} ↔
      p ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i} := by
  let q : PrimeSpectrum (BaseRing n) := pivotProjection K n p
  let p' : PrimeSpectrum (MvPolynomial (Fin n) K) := p
  change q ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i} ↔
    p' ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}
  rw [PrimeSpectrum.mem_zeroLocus,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,
    Set.singleton_subset_iff]
  change algebraMap (BaseRing n) (MvPolynomial (Fin n) K) (∏ i ∈ I, X i) ∈ p.asIdeal ↔ _
  simp [map_prod,p']


theorem field_etale_lift {V U : Scheme.{0}} (a : V ⟶ U) (b : V ⟶ fieldBase K)
    (e : U ⟶ Spec (CommRingCat.of (BaseRing n))) [Etale e]
    (h : IsPullback a b (e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n))))
      (fieldProjection K)) :
    ∃ g : V ⟶ fieldAffine K n, Etale g ∧ g ≫ pivotProjection K n = a ≫ e ∧
      g ≫ pivotBase K n = b := by
  let p := pivot_field_pullback K n
  have he : (a ≫ e) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n))) =
      b ≫ fieldProjection K := by rw [Category.assoc]; exact h.w
  let g := p.lift _ _ he
  have hg : g ≫ pivotProjection K n = a ≫ e := p.lift_fst _ _ _
  have hb : g ≫ pivotBase K n = b := p.lift_snd _ _ _
  have h' : IsPullback (g ≫ pivotBase K n) a (fieldProjection K)
      (e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n)))) := by
    rw [hb]
    exact h.flip
  have hk := h'.of_right hg p.flip
  exact ⟨g,MorphismProperty.of_isPullback hk.flip inferInstance,hg,hb⟩


theorem field_crossing_charts (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n) :
    fieldCrossings K n := by
  let : NeZero n := ⟨by omega⟩
  intro x
  let p := pullback.fst (toSpec n) (fieldProjection K)
  let r := pullback.snd (toSpec n) (fieldProjection K)
  have hc := (full_vojta_pair hn).crossings
  rw [full_range] at hc
  obtain ⟨U,j,e,I,v,hj,he,hv,hq,hi,hD⟩ := hc (p x)
  let V := pullback p j
  let s : V ⟶ fieldGraph K n := pullback.fst p j
  let a : V ⟶ U := pullback.snd p j
  have hs : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (pullback.fst p j))
  have hpa : IsPullback a (s ≫ r) (j ≫ toSpec n) (fieldProjection K) :=
    ((IsPullback.of_hasPullback p j).paste_horiz
      (IsPullback.of_hasPullback (toSpec n) (fieldProjection K)).flip).flip
  have hpb : IsPullback a (s ≫ r) (e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n))))
      (fieldProjection K) := by
    rw [←hq] at hpa
    exact hpa
  obtain ⟨g,hg,hge,hgr⟩ := field_etale_lift a (s ≫ r) e hpb
  have hx : x ∈ Set.range s := by
    change x ∈ Set.range (pullback.fst p j)
    rw [Scheme.Pullback.range_fst]
    exact ⟨v,hv⟩
  obtain ⟨w,hw⟩ := hx
  refine ⟨V,s,g,I,w,hs,hg,hw,hgr,?_,?_⟩
  · intro i h
    apply (field_coordinate_mem _ i).mp
    change X i ∈ ((g ≫ pivotProjection K n) w).asIdeal
    rw [hge]
    have hv' : a w = v := j.isOpenEmbedding.injective
      ((congrArg (fun q => q w) (show a ≫ j = s ≫ p from pullback.condition.symm)).trans
        ((congrArg p hw).trans hv.symm))
    change X i ∈ (e (a w)).asIdeal
    rw [hv']
    exact hi i h
  · ext z
    change p (s z) ∈ fullSupport n ↔ g z ∈ PrimeSpectrum.zeroLocus _
    have hp : s ≫ p = a ≫ j := pullback.condition
    rw [show p (s z) = j (a z) from congrArg (fun q => q z) hp]
    have hd := Set.ext_iff.mp hD (a z)
    change j (a z) ∈ fullSupport n ↔ e (a z) ∈ PrimeSpectrum.zeroLocus _ at hd
    rw [hd,←field_coordinate_locus (g z) I]
    exact iff_of_eq (congrArg (fun q => q z ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}) hge.symm)

end SelmerRank.HigherRecord
