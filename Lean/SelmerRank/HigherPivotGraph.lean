import SelmerRank.HigherArchPivot

/-! The valid lifts of the compact window and the distinctness
test are given by one real-exponential graph in mixed coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open HigherWeilLattice WeilPairAction
variable {K : Type} [Field K] [NumberField K] {m n d : ℕ}

theorem constant_region {X : Type} [AddCommGroup X] [Module ℝ X]
    (R : X → Prop) (hR : RealExpRegion X R) :
    UniformRegion (fun _ : Unit => {x | R x}) := by
  let f : (ℝ × X) × ℝ →ₗ[ℝ] X := (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)
  refine UniformRegion.of_graph _ (hR.comp f) (fun _ => ⟨0,?_⟩)
  ext x
  exact ⟨fun hx => ⟨0,hx⟩,fun ⟨_,hx⟩ => hx⟩

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def matrixEntries (l : V →ₗ[ℝ] Mat m (mixedSpace K)) :
    Mat m (RealEntries K V) :=
  fun i j => entryLinear (⟨⟨fun z => l z i j,fun _ _ => by simp⟩,fun _ _ => by simp⟩)

theorem matrix_entries (l : V →ₗ[ℝ] Mat m (mixedSpace K)) (z : V) :
    (matrixEntries l).map (entryValue z) = l z := rfl

def vectorEntries (l : V →ₗ[ℝ] Space d K) : Fin d → RealEntries K V :=
  fun i => entryLinear ((LinearMap.proj i).comp l)

theorem vector_entries (l : V →ₗ[ℝ] Space d K) (z : V) :
    entryValue z ∘ vectorEntries l = l z := rfl

theorem distinct_region (i : Fin n) :
    UniformRegion (fun _ : Unit => {z : LiftPair K m n × LiftPair K m n | ¬ samePivot i z.1 z.2}) := by
  let A := (LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ (LiftPair K m n) (LiftPair K m n))
  let B := (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ (LiftPair K m n) (LiftPair K m n))
  let C := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ (LiftPair K m n) (LiftPair K m n))
  let D := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ (LiftPair K m n) (LiftPair K m n))
  refine constant_region _ ?_
  have h := (same_pivot_region (matrixEntries A) (matrixEntries B) i
    (matrixEntries C) (matrixEntries D)).not
  simp_rw [matrix_entries] at h
  exact h

abbrev WindowArgs (K : Type) [Field K] [NumberField K] (d : ℕ) :=
  (Index d K → ℝ) × Space d K

variable (L : ∀ R : Type, [CommRing R] → Mat m R → Mat n R → Mat d R)
    (hL : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) a b,
      (L R a b).map φ = L S (a.map φ) (b.map φ))

def liftRegion (k : ℕ) (i : Fin n) : Set (WindowArgs K d × LiftPair K m n) :=
  {z | PivotValid k i z.2 ∧ (coords d K).symm z.1.1 = L _ z.2.1 z.2.2 *ᵥ z.1.2}

include hL in
theorem lift_region (k : ℕ) (i : Fin n) :
    UniformRegion (fun _ : Unit => liftRegion L (K:=K) k i) := by
  let X := WindowArgs K d
  let Y := LiftPair K m n
  let A := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ X Y)
  let B := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ X Y)
  let x := (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ X Y)
  let y := (coords d K).symm.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ X Y))
  refine constant_region _ ?_
  have h := (valid_region (matrixEntries A) (matrixEntries B) k i).and
    (action_region (matrixEntries A) (matrixEntries B) L hL (vectorEntries x) (vectorEntries y))
  simp_rw [matrix_entries,vector_entries] at h
  exact h


theorem lift_region_four :
    UniformRegion (fun _ : Unit => liftRegion (fun _ _ => quadricActionMatrix) (K:=K) 1 0) :=
  lift_region _ (fun _ _ _ _ φ => quadricActionMatrix_map φ) 1 0

theorem lift_region_five :
    UniformRegion (fun _ : Unit => liftRegion (fun _ _ => pfaffianActionMatrix) (K:=K) 2 0) :=
  lift_region _ (fun _ _ _ _ φ => pfaffianActionMatrix_map φ) 2 0

end SelmerRank.HigherSiegel
