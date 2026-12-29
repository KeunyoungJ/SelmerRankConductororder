import SelmerRank.HigherDiagonalContact
import SelmerRank.HigherDiagonalLog

/-! The fixed-field diagonal inequality with the exceptional place
removed. The input records the height and counting comparisons needed
on the dense open of the double blowup. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def affinePrime (x : Fin n → K) : PrimeSpectrum (MvPolynomial (Fin n) K) :=
  ⟨RingHom.ker (eval x),RingHom.ker_isPrime _⟩

omit [NumberField K] in
theorem dense_exceptional_polynomial {W : Type} [TopologicalSpace W]
    (U : Set (PrimeSpectrum (MvPolynomial (Fin n) K))) (hU : IsOpen U)
    (s : U → W) (hs : Continuous s) (hd : DenseRange s)
    (Z : Set W) (hZ : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧
      ∀ x : Fin n → K, eval x f ≠ 0 → ∃ h : affinePrime x ∈ U, s ⟨affinePrime x,h⟩ ∉ Z := by
  let V := s ⁻¹' Zᶜ
  have hv : IsOpen V := hZ.isOpen_compl.preimage hs
  obtain ⟨x,hx⟩ := hd.exists_mem_open hZ.isOpen_compl (Set.nonempty_compl.mpr hp)
  let A := Subtype.val '' V
  have ha : IsOpen A := hU.isOpenMap_subtype_val _ hv
  obtain ⟨_,⟨f,rfl⟩,hf,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    ha x.val ⟨x,hx,rfl⟩
  refine ⟨f,fun he => (PrimeSpectrum.mem_basicOpen _ _).mp hf
    (he ▸ x.val.asIdeal.zero_mem),fun y hy => ?_⟩
  obtain ⟨z,hz,he⟩ := hsub ((PrimeSpectrum.mem_basicOpen f (affinePrime y)).mpr hy)
  refine ⟨he ▸ z.property,?_⟩
  exact (show (⟨affinePrime y,he ▸ z.property⟩ : U) = z from Subtype.ext he.symm).symm ▸ hz


section Full
variable [NeZero n]

/-- Data restricted to the dense open of tuples away from the marked
points and the diagonal. The lift is used only to pull back the exceptional set. -/
structure DiagonalData (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₀ : FinitePrime K) where
  W : Type
  topology : TopologicalSpace W
  U : Set (PrimeSpectrum (MvPolynomial (Fin n) K))
  openU : IsOpen U
  lift : U → W
  continuousLift : @Continuous _ _ _ topology lift
  denseLift : @DenseRange W topology _ lift
  point : (x : Fin n → K) → affine x ≠ 0 → W
  liftPoint : ∀ (x : Fin n → K) (hx : affine x ≠ 0) (h : affinePrime x ∈ U),
    point x hx = lift ⟨affinePrime x,h⟩
  logHeight : (x : Fin n → K) → affine x ≠ 0 → ℝ
  baseHeight : (x : Fin n → K) → affine x ≠ 0 → ℝ
  count : (x : Fin n → K) → affine x ≠ 0 → ℝ

variable {v₀ : FinitePrime K} (D : DiagonalData K n v₀)

def DiagonalData.inequality (D : DiagonalData K n v₀) (τ : ℚ) : Prop :=
  let := D.topology
  ∃ (Z : Set D.W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
    ∀ (x : Fin n → K) (hx : affine x ≠ 0), D.point x hx ∉ Z →
      D.logHeight x hx ≤ D.count x hx + (τ:ℝ)*D.baseHeight x hx + C

def DiagonalData.comparison (D : DiagonalData K n v₀) : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, ∀ (x : Fin n → K) (hx : affine x ≠ 0),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (∃ i j, x i ≠ x j) →
      fieldDifferenceHeight (((logWeight n).tensor diagonalWeight).bundle n).difference
        (fieldGraphMorphism x hx) ≤ D.logHeight x hx + C₁ ∧
      D.baseHeight x hx ≤ fieldDifferenceHeight (baseWeight.bundle n).difference
        (fieldGraphMorphism x hx) + C₂ ∧
      D.count x hx ≤ fullCount v₀ x hx + C₃

end Full


theorem full_spacing {v₀ : FinitePrime K} [NeZero n] (hn : 3 ≤ n) {τ : ℚ} (hτ : 0 < τ)
    (D : DiagonalData K n v₀) (hc : D.comparison) (hA : D.inequality τ) :
    ChartDiagonalInequality v₀ n 1 (τ:ℝ) := by
  let := D.topology
  obtain ⟨Z,C,hZ,hproper,h⟩ := hA
  obtain ⟨C₁,C₂,C₃,hc⟩ := hc
  obtain ⟨f,hf,hpoly⟩ := dense_exceptional_polynomial D.U D.openU D.lift
    D.continuousLift D.denseLift Z hZ hproper
  let j : Fin n := ⟨1,by omega⟩
  have hj : j ≠ 0 := by simp [j,Fin.ext_iff]
  let g := (X j-X 0 : MvPolynomial (Fin n) K)*f
  let B := (Module.finrank ℚ K:ℝ)*Real.log 4
  let C' := C+C₁+(τ:ℝ)*C₂+C₃+((n:ℝ)-1)*B
  refine ⟨g,C',mul_ne_zero (sub_ne_zero.mpr (fun he => hj (X_injective he))) hf,?_⟩
  intro x c hx hne k hk hke
  have he : (x j-x 0)*eval x f ≠ 0 := by simpa [g] using hne
  have hd : ∃ i j, x i ≠ x j := ⟨j,0,sub_ne_zero.mp (left_ne_zero_of_mul he)⟩
  have hr (i : Fin n) : x i ≠ 0 ∧ x i ≠ 1 := ⟨(hx i).1,(hx i).2.1⟩
  have ha := graphAffine_ne_zero x hr hd
  obtain ⟨hu,hz⟩ := hpoly x (right_ne_zero_of_mul he)
  have hineq := h x ha (by rw [D.liftPoint x ha hu]; exact hz)
  obtain ⟨hlog,hbase,hcount⟩ := hc x ha hr hd
  rw [field_full_log_height (by omega)] at hlog
  rw [fieldBaseWeight_height] at hbase
  have hb := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (τ:ℝ) by exact_mod_cast hτ.le)
  have ht := full_count_bound v₀ x ha hr hd
  obtain ⟨i,j,hd',heq⟩ := chart_exceptionalFactor_eq v₀ c x hx hd k hk hke
  have hexc := graphExceptionalHeight_lower x hr hd (FinitePlace.mk v₀)
  rw [heq] at hexc ht
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hexc (show 0 ≤ (n:ℝ)-2 by linarith)
  refine ⟨i,j,hd',?_⟩
  simp_rw [spacingHeight_log_identity,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Height.logHeight₁_eq_log_mulHeight₁]
  dsimp only [C',B,graphBaseHeight] at *
  push_cast
  linarith only [hineq,hlog,hb,hcount,ht,hmul]


def DiagonalVojta (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ v₀ : FinitePrime K, ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∃ D : DiagonalData K n v₀, D.comparison ∧ ∀ τ : ℚ, 0 < τ → D.inequality τ

theorem chart_diagonal_of_VK (h : DiagonalVojta K) : ChartDiagonalInput K 1 := by
  obtain ⟨v₀,hv⟩ := h
  refine ⟨v₀,fun n hn _ τ hτ _ => ?_⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨D,hc,hA⟩ := hv n hn
  exact full_spacing hn hτ D hc (hA τ hτ)

theorem marked_series_of_VK (h : DiagonalVojta K) : MarkedSeriesConvergence K :=
  markedSeriesConvergence_of_chartDiagonal (chart_diagonal_of_VK h)

end SelmerRank.HigherRecord
