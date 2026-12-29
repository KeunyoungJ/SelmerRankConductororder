import SelmerRank.HigherOrrDiagonal
import SelmerRank.HigherOrrBox
import SelmerRank.HigherBetaCover

/-! The single-block arithmetic covering used here is the specialization
of Orr, Height bounds and the Siegel property, Algebra & Number Theory
12 (2018), §§2B, 2D, Theorem 2.2, pp. 459–461.
https://msp.org/ant/2018/12-2/ant-v12-n2-p09-s.pdf#page=8

Use restriction of scalars of SL, the standard lattice, the lower
triangular parabolic, and the real split diagonal with successive
ratios 4^(s*x_i). The compact subgroup is orthogonal or unitary,
with its determinant-one part used in the reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open CubicWeilFinite HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev ArchBlock (K : Type) [Field K] (n : ℕ) :=
  ∀ v : InfinitePlace K, GL (Fin (n+1)) v.Completion

def blockMap (K : Type) [Field K] (n : ℕ) : GL (Fin (n+1)) K →* ArchBlock K n :=
  MonoidHom.pi fun v => GeneralLinearGroup.map (algebraMap K v.Completion)

def phaseBlock {F : Type} [Field F] (n : ℕ) (t : Fˣ) : GL (Fin (n+1)) F :=
  diagonalGL (fun i => if i = 0 then t.val else 1) (fun i => by split <;> simp)

theorem phase_block_det {F : Type} [Field F] (t : Fˣ) :
    GeneralLinearGroup.det (phaseBlock n t) = t := by
  apply Units.ext
  change (Matrix.diagonal (fun i : Fin (n+1) => if i = 0 then t.val else 1)).det = (t:F)
  rw [det_diagonal]
  simp

structure OrrBlock (K : Type) [Field K] [NumberField K] (n s : ℕ) where
  D : Finset (GL (Fin (n+1)) K)
  Ω : Set (ArchBlock K n)
  C : ∀ v : InfinitePlace K, Subgroup (GL (Fin (n+1)) v.Completion)
  a : ℝ
  compact : IsCompact Ω
  lower : ∀ x ∈ Ω, ∀ v, x v ∈ lowerGroup _ _
  special : ∀ x ∈ Ω, ∀ v, GeneralLinearGroup.det (x v) = 1
  compactC : ∀ v, IsCompact (C v : Set (GL (Fin (n+1)) v.Completion))
  phase : ∀ v (t : v.Completionˣ), ‖t.val‖ = 1 → phaseBlock n t ∈ C v
  unitary : ∀ v g, g ∈ C v → ∀ i j, ‖(g⁻¹).val i j‖ = ‖g.val j i‖
  rational : ∀ d ∈ D, GeneralLinearGroup.det d = 1
  reduction : ∀ x : ArchBlock K n, (∀ v, GeneralLinearGroup.det (x v) = 1) →
    ∃ (γ : GL (Fin (n+1)) K), Arrow 1 1 γ ∧ GeneralLinearGroup.det γ = 1 ∧
      ∃ d ∈ D, ∃ w ∈ Ω, ∃ y : Fin n → ℝ, (∀ i, a ≤ y i) ∧
        ∃ c : ArchBlock K n, (∀ v, c v ∈ C v) ∧ (∀ v, GeneralLinearGroup.det (c v) = 1) ∧
        x = blockMap K n γ * (blockMap K n d * (w * (fun v => continuousTorus v s y) * c))

def OrrSingle (K : Type) [Field K] [NumberField K] (n s : ℕ) : Prop :=
  Nonempty (OrrBlock K n s)

end SelmerRank.HigherSiegel
