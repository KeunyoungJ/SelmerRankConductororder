import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-! Matching finite sets of equal cardinality by disjoint balls,
with an action preserving distances between the two sets. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical Topology
namespace SelmerRank.HigherRecord

variable {P Q M G : Type} [Finite P] [Finite Q] [MetricSpace M]

theorem finite_separation (f : P → M) (hf : Function.Injective f) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (f x) (f y) < r+r → x = y := by
  let t := {z : P × P // z.1 ≠ z.2}
  let d := fun z : t => dist (f z.val.1) (f z.val.2)
  have h : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : t, r+r < d z := by
    rw [Filter.eventually_all]
    intro z
    have hz : 0 < d z := dist_pos.mpr (hf.ne z.property)
    exact ((continuous_id (X:=ℝ)).add continuous_id).continuousAt.eventually
      (gt_mem_nhds (show (0:ℝ)+0 < d z by simpa using hz))
  obtain ⟨r,hr,h'⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioi 0)).exists
  exact ⟨r,h',fun x y he => by
    by_contra hxy
    exact (hr ⟨(x,y),hxy⟩).not_gt he⟩

theorem finite_equivariant_approx (f : P → M) (g : Q → M) (a : G → P → P) (b : G → Q → Q)
    (h : ∀ σ x y, dist (f (a σ x)) (g (b σ y)) = dist (f x) (g y))
    (hc : Nat.card P = Nat.card Q)
    (r : ℝ) (hsep : ∀ x y, dist (f x) (f y) < r+r → x = y)
    (hnear : ∀ x, ∃ y, dist (f x) (g y) < r) :
    ∃ e : P ≃ Q, ∀ σ x, e (a σ x) = b σ (e x) := by
  choose u hu using hnear
  have hi : Function.Injective u := by
    intro x y he
    apply hsep
    have hl := (dist_triangle (f x) (g (u x)) (f y)).trans_lt
      (add_lt_add (hu x) (by rw [dist_comm,he]; exact hu y))
    exact hl
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Q
  have hb : Function.Bijective u :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simpa [Nat.card_eq_fintype_card] using hc⟩
  refine ⟨Equiv.ofBijective u hb,fun σ x => ?_⟩
  obtain ⟨y,hy⟩ := hb.2 (b σ (u x))
  have he : a σ x = y := by
    apply hsep
    refine (dist_triangle (f (a σ x)) (g (b σ (u x))) (f y)).trans_lt (add_lt_add ?_ ?_)
    · rw [h]
      exact hu x
    · rw [dist_comm,←hy]
      exact hu y
  exact (congrArg u he).trans hy

end SelmerRank.HigherRecord

