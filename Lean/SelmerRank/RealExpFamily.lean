import SelmerRank.ArchConductorVolume
import Mathlib.LinearAlgebra.Basis.Prod

/-! A restricted expression language for the real exponential structure.
All constructors are real-exponential definable operations. The language
suffices for the fixed archimedean conductor regions. -/

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical

namespace SelmerRank

inductive RealExpScalar (E : Type) [AddCommGroup E] [Module ℝ E] : (E → ℝ) → Prop
  | const (c : ℝ) : RealExpScalar E (fun _ => c)
  | linear (l : E →ₗ[ℝ] ℝ) : RealExpScalar E l
  | add {f g} : RealExpScalar E f → RealExpScalar E g → RealExpScalar E (fun x => f x+g x)
  | mul {f g} : RealExpScalar E f → RealExpScalar E g → RealExpScalar E (fun x => f x*g x)
  | neg {f} : RealExpScalar E f → RealExpScalar E (fun x => -f x)
  | inv {f} : RealExpScalar E f → RealExpScalar E (fun x => (f x)⁻¹)
  | abs {f} : RealExpScalar E f → RealExpScalar E (fun x => |f x|)
  | max {f g} : RealExpScalar E f → RealExpScalar E g → RealExpScalar E (fun x => max (f x) (g x))
  | sqrt {f} : RealExpScalar E f → RealExpScalar E (fun x => Real.sqrt (f x))
  | log {f} : RealExpScalar E f → RealExpScalar E (fun x => Real.log (f x))

namespace RealExpScalar
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem sub {f g : E → ℝ} (hf : RealExpScalar E f) (hg : RealExpScalar E g) :
    RealExpScalar E (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div {f g : E → ℝ} (hf : RealExpScalar E f) (hg : RealExpScalar E g) :
    RealExpScalar E (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem pow {f : E → ℝ} (hf : RealExpScalar E f) (n : ℕ) :
    RealExpScalar E (fun x => f x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (h : ∀ i ∈ s, RealExpScalar E (f i)) :
    RealExpScalar E (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hg := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hf.add hg

theorem prod {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (h : ∀ i ∈ s, RealExpScalar E (f i)) :
    RealExpScalar E (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | @insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hg := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using hf.mul hg

theorem comp {f : E → ℝ} (hf : RealExpScalar E f) (l : F →ₗ[ℝ] E) :
    RealExpScalar F (fun x => f (l x)) := by
  induction hf with
  | const c => exact const c
  | linear k => exact linear (k.comp l)
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | neg _ hf => exact hf.neg
  | inv _ hf => exact hf.inv
  | abs _ hf => exact hf.abs
  | max _ _ hf hg => exact hf.max hg
  | sqrt _ hf => exact hf.sqrt
  | log _ hf => exact hf.log

end RealExpScalar

inductive RealExpRegion (E : Type) [AddCommGroup E] [Module ℝ E] : (E → Prop) → Prop
  | truth : RealExpRegion E (fun _ => True)
  | lt {f g} : RealExpScalar E f → RealExpScalar E g → RealExpRegion E (fun x => f x < g x)
  | le {f g} : RealExpScalar E f → RealExpScalar E g → RealExpRegion E (fun x => f x ≤ g x)
  | eq {f g} : RealExpScalar E f → RealExpScalar E g → RealExpRegion E (fun x => f x = g x)
  | and {p q} : RealExpRegion E p → RealExpRegion E q → RealExpRegion E (fun x => p x ∧ q x)
  | not {p} : RealExpRegion E p → RealExpRegion E (fun x => ¬p x)

namespace RealExpRegion
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem allFinset {ι : Type} (s : Finset ι) (p : ι → E → Prop)
    (hp : ∀ i ∈ s, RealExpRegion E (p i)) :
    RealExpRegion E (fun x => ∀ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (truth : RealExpRegion E (fun _ => True))
  | @insert i s hi ih =>
    have h1 := hp i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    have he : (fun x => ∀ j ∈ insert i s, p j x) = fun x => p i x ∧ ∀ j ∈ s, p j x := by
      funext x
      exact propext (Finset.forall_mem_insert _ _ _)
    rw [he]
    exact h1.and h2

theorem all {ι : Type} [Fintype ι] (p : ι → E → Prop) (hp : ∀ i, RealExpRegion E (p i)) :
    RealExpRegion E (fun x => ∀ i, p i x) := by
  simpa only [Finset.mem_univ,true_implies] using allFinset Finset.univ p (fun i _ => hp i)

theorem comp {p : E → Prop} (hp : RealExpRegion E p) (l : F →ₗ[ℝ] E) :
    RealExpRegion F (fun x => p (l x)) := by
  induction hp with
  | truth => exact truth
  | lt hf hg => exact lt (hf.comp l) (hg.comp l)
  | le hf hg => exact le (hf.comp l) (hg.comp l)
  | eq hf hg => exact eq (hf.comp l) (hg.comp l)
  | and _ _ hp hq => exact hp.and hq
  | not _ hp => exact hp.not

end RealExpRegion

end SelmerRank
