import SelmerRank.RealExpFamily
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! Published input: Barroero--Widmer, Counting lattice points and
o-minimal structures, IMRN 2014, 4932--4957, Theorem 1.3
(https://doi.org/10.1093/imrn/rnt102; author's version
https://www.ma.rhul.ac.uk/mwidmer/Publications/Omincount_final.pdf).
The real exponential structure is o-minimal by Wilkie, as recalled
in their Section 1. The following proposition is the theorem restricted
to the finite expression language RealExpRegion; coordinate indices
are arbitrary finite sets and the parameter space has real coordinates.
The error is written as a sum over proper coordinate subsets. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Module
open scoped Classical Topology

namespace SelmerRank

variable {ι : Type} [Fintype ι]

def euclideanCoordinateNorm (x : ι → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

def successiveMinimum (L : Submodule ℤ (ι → ℝ)) (j : ℕ) : ℝ :=
  sInf {r | 0 ≤ r ∧ ∃ v : Fin j → (ι → ℝ), LinearIndependent ℝ v ∧
    ∀ i, v i ∈ L ∧ euclideanCoordinateNorm (v i) ≤ r}

def coordinateProjection (S : Finset ι) (x : ι → ℝ) : S → ℝ := fun i => x i.val

def coordinateProjectionVolume (S : Finset ι) (U : Set (ι → ℝ)) : ℝ :=
  if S = ∅ then 1 else volume.real (coordinateProjection S '' U)

def latticeDiscrepancy (L : Submodule ℤ (ι → ℝ)) (U : Set (ι → ℝ)) : ℝ :=
  |(Nat.card {x : ι → ℝ // x ∈ L ∧ x ∈ U}:ℝ) - volume.real U / ZLattice.covolume L|

def projectedLatticeError (L : Submodule ℤ (ι → ℝ)) (U : Set (ι → ℝ)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ),
    coordinateProjectionVolume S U / (∏ j ∈ Finset.range S.card, successiveMinimum L (j+1))

def BarroeroWidmerInput : Prop :=
  ∀ (ι P : Type) [Fintype ι] [Nonempty ι] [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    (F : P × (ι → ℝ) → Prop), RealExpRegion _ F →
    (∀ t : P, Bornology.IsBounded {x | F (t,x)}) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : P) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
      latticeDiscrepancy L {x | F (t,x)} ≤ C*projectedLatticeError L {x | F (t,x)}

theorem euclideanCoordinateNorm_ge (x : ι → ℝ) (i : ι) :
    |x i| ≤ euclideanCoordinateNorm x := by
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

theorem successiveMinimum_ge (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ Fintype.card ι) {d : ℝ} (_hd : 0 < d)
    (hL : ∀ x ∈ L, x ≠ 0 → d ≤ euclideanCoordinateNorm x) :
    d ≤ successiveMinimum L j := by
  unfold successiveMinimum
  apply le_csInf
  · let b := (IsZLattice.basis L).ofZLatticeBasis ℝ L
    let e : Fin j → ι := fun i => (Fintype.equivFin ι).symm (Fin.castLE hj' i)
    let v : Fin j → (ι → ℝ) := fun i => b (e i)
    have hlin : LinearIndependent ℝ v := b.linearIndependent.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hj'))
    let r := ∑ i : Fin j, euclideanCoordinateNorm (v i)
    have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨r,hr,v,hlin,?_⟩
    intro i
    refine ⟨?_,Finset.single_le_sum (fun k _ => norm_nonneg (WithLp.toLp 2 (v k))) (Finset.mem_univ i)⟩
    change b (e i) ∈ L
    rw [Basis.ofZLatticeBasis_apply]
    exact (IsZLattice.basis L (e i)).property
  · intro r hr
    obtain ⟨_,v,hlin,hv⟩ := hr
    let i : Fin j := ⟨0,hj⟩
    exact (hL _ (hv i).1 (hlin.ne_zero i)).trans (hv i).2

omit [Fintype ι] in
theorem coordinateProjectionVolume_le_box (U : Set (ι → ℝ)) (l u : ι → ℝ)
    (h : ∀ x ∈ U, ∀ i, l i ≤ x i ∧ x i ≤ u i) (hu : ∀ i, l i ≤ u i)
    (S : Finset ι) : coordinateProjectionVolume S U ≤ ∏ i ∈ S, (u i-l i) := by
  by_cases hS : S = ∅
  · simp [coordinateProjectionVolume,hS]
  · rw [coordinateProjectionVolume,ite_eq_right hS]
    let T : Set (S → ℝ) := Set.pi univ (fun i => Icc (l i.val) (u i.val))
    have hT : volume T < ⊤ := (isCompact_univ_pi (fun _ => isCompact_Icc)).measure_lt_top
    have hs : coordinateProjection S '' U ⊆ T := by
      rintro _ ⟨x,hx,rfl⟩
      intro i _
      exact h x hx i.val
    apply (measureReal_mono hs hT.ne).trans_eq
    unfold T
    rw [Measure.real_def,volume_pi,Measure.pi_pi]
    simp_rw [Real.volume_Icc,ENNReal.toReal_prod,ENNReal.toReal_ofReal (sub_nonneg.mpr (hu _))]
    exact Finset.prod_attach S (fun i => u i-l i)

theorem projectedLatticeError_le_box (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (U : Set (ι → ℝ)) (l u : ι → ℝ) (h : ∀ x ∈ U, ∀ i, l i ≤ x i ∧ x i ≤ u i)
    (hu : ∀ i, l i ≤ u i) {d : ℝ} (hd : 0 < d)
    (hL : ∀ x ∈ L, x ≠ 0 → d ≤ euclideanCoordinateNorm x) :
    projectedLatticeError L U ≤
      ∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ),
        (∏ i ∈ S, (u i-l i))/d^S.card := by
  unfold projectedLatticeError
  apply Finset.sum_le_sum
  intro S hS
  have hcard : S.card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hS).2⟩)
  have hprod : d^S.card ≤ ∏ j ∈ Finset.range S.card, successiveMinimum L (j+1) := by
    rw [← show (∏ _ ∈ Finset.range S.card,d) = d^S.card by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => hd.le)
    intro j hj
    exact successiveMinimum_ge L (by omega) (by have := Finset.mem_range.mp hj; omega) hd hL
  exact div_le_div_of_nonneg_right (coordinateProjectionVolume_le_box U l u h hu S)
    ((pow_pos hd _).le.trans hprod) |>.trans
      (div_le_div_of_nonneg_left (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hu i)) (pow_pos hd _) hprod)

end SelmerRank
