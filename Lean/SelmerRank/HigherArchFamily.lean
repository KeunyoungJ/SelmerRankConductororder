import SelmerRank.HigherArchSectionRegion
import SelmerRank.HigherShellRegion

/-! A finite collection of layers, including the uncut and cut
versions, can be described by a single graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilLattice
variable {T X J L : Type} [AddCommGroup X] [Module ℝ X]

theorem uniform_family [Fintype J] (A : T → J → Set X)
    (hA : ∀ j, UniformRegion (fun t => A t j)) :
    UniformRegion (fun z : T × J => A z.1 z.2) := by
  let B (j : J) := fun z : T × J => if z.2 = j then A z.1 j else ∅
  have hB (j : J) : UniformRegion (B j) :=
    ((hA j).reindex Prod.fst).guard _
  have h (s : Finset J) : UniformRegion (fun z => ⋃ j ∈ s, B j z) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,0,fun _ => ¬True,RealExpRegion.truth.not,fun _ => ⟨0,?_⟩⟩
      ext x
      simp
    | @insert j s hj hs =>
      simpa only [Finset.set_biUnion_insert] using (hB j).union hs
  convert h Finset.univ using 1
  funext z
  ext x
  simp only [Finset.mem_univ, iUnion_true,mem_iUnion,B]
  constructor
  · intro hx
    exact ⟨z.2,by rw [ite_eq_left rfl]; exact hx⟩
  · rintro ⟨j,hj⟩
    split at hj
    · subst j
      exact hj
    · exact False.elim hj

theorem uniform_cuts (A : T → Set X) (B : T → L → Set X)
    (hA : UniformRegion A) (hB : UniformRegion (fun z : T × L => B z.1 z.2)) :
    UniformRegion (fun z : T × Option L => z.2.elim (A z.1) (B z.1)) := by
  let C := fun z : T × Option L => if z.2 = none then A z.1 else ∅
  let D := fun z : T × Option L => if h : z.2.isSome then B z.1 (z.2.get h) else ∅
  have hc : UniformRegion C := by
    convert (hA.reindex (Prod.fst : T × Option L → T)).guard (fun z => z.2 = none) using 1
    funext z
    by_cases hz : z.2 = none <;> simp [C,hz]
  by_cases h : Nonempty L
  · let f (z : T × Option L) := (z.1,z.2.getD h.some)
    have hd : UniformRegion D := by
      convert (hB.reindex f).guard (fun z => z.2.isSome) using 1
      funext z
      cases hz : z.2 <;> simp [D,f,hz]
    convert hc.union hd using 1
    funext z
    cases hz : z.2 <;> simp [C,D,hz]
  · convert hc using 1
    funext z
    cases he : z.2 with
    | none => simp [C,he]
    | some l => exact (h ⟨l⟩).elim

end SelmerRank.HigherSiegel
