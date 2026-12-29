import SelmerRank.CubicWeilClasses
import SelmerRank.CubicWeilMarked
import SelmerRank.CubicWeilUnit
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev Arch (m : ℕ) (K : Type) [Field K] := ∀ v : InfinitePlace K, Rows m v.Completion

def right (g : GL (Fin m) K) (G : Arch m K) : Arch m K :=
  fun v i j => (Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val) i j

def Regular (G : Arch m K) := ∀ v, (Matrix.of (G v)).det ≠ 0

def modulus (G : Arch m K) : ℝ := ∏ v, ‖(Matrix.of (G v)).det‖ ^ v.mult

def window (A : Ideals m K) (r : ℝ) : Set (Arch m K) :=
  {G | Real.log (r * (∏ i, norm (A i)) * modulus G) ∈ Set.Ico 0 1}

abbrev Family₃ (K : Type) [Field K] [NumberField K] :=
  CubicAdelicClass K → Set (CubicArchGroup K)

abbrev Family₂ (K : Type) [Field K] [NumberField K] :=
  QuarticAdelicClass K → Set (QuarticArchGroup K)

def D₃ (F : Family₃ K) (q : CubicAdelicClass K) : Set (Arch 3 K) :=
  {G | Regular G ∧ (projectiveThree G).1 ∈ CubicWeilUnit.domain K ∧ (projectiveThree G).2 ∈ F q}

def D₂ (H : Family₂ K) (i : QuarticAdelicClass K) : Set (Arch 2 K) :=
  {G | Regular G ∧ (projectiveTwo G).1 ∈ CubicWeilUnit.domain K ∧ (projectiveTwo G).2 ∈ H i}

abbrev Src (K : Type) [Field K] [NumberField K] :=
  (CubicAdelicClass K × Cl K) × CubicWeilValue.RationalVectors K

abbrev Dst (K : Type) [Field K] [NumberField K] :=
  IntegralContent K × (QuarticAdelicClass K × Cl K)

def source (a : Src K) : Ideals 3 K := tuple₃ a.1.1 a.1.2

def target (b : Dst K) : Ideals 3 K := split (first b.1) (tuple₂ b.2.1 b.2.2)

def src (F : Family₃ K) (a : Src K) : Set (Arch 3 K) :=
  {G | VecMem (source a) a.2.val ∧ G ∈ D₃ F a.1.1}

abbrev Fibre (K : Type) [Field K] :=
  ∀ v : InfinitePlace K, Vec 3 v.Completion × FreeRows v.Completion

def assemble (w : Fibre K) : Arch 3 K := fun v => CubicWeilArch.join (w v)

def mixedRow (w : Fibre K) : Fin 2 → mixedSpace K :=
  fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => (w v).2.1 i)

def lower (w : Fibre K) : Arch 2 K := fun v => (w v).2.2

/-- At a nonzero first pivot this is the product by the inverse SL₃ section.
The adjugate formula extends the coordinates measurably to every matrix. -/
def remove {E : Type} [NontriviallyNormedField E] (G : Rows 3 E) : Matrix (Fin 3) (Fin 3) E :=
  (sectionMat (fun i => G i 0)).adjugate * Matrix.of G

def decompose (G : Arch 3 K) : Fibre K := fun v =>
  (fun i => G v i 0,fun i => remove (G v) 0 i.succ,
    fun i j => remove (G v) i.succ j.succ)

def dst (H : Family₂ K) (b : Dst K) : Set (Arch 3 K) :=
  {G | (∀ v, G v 0 0 ≠ 0) ∧
    mixedRow (decompose G) ∈ rowDomain (first b.1) (tuple₂ b.2.1 b.2.2) ∧
    lower (decompose G) ∈ D₂ H b.2.1}

def Rel (a : Src K) (b : Dst K) (g : GL (Fin 3) K) :=
  Arrow (source a) (target b) g ∧ g.val *ᵥ e₁ K = a.2.val

omit [NumberField K] in
theorem right_mul (g h : GL (Fin m) K) (G : Arch m K) :
    right h (right g G) = right (g*h) G := by
  funext v i j
  change ((Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val) *
    (GeneralLinearGroup.map (algebraMap K v.Completion) h).val) i j = _
  rw [right,map_mul,Units.val_mul,Matrix.mul_assoc]

omit [NumberField K] in
theorem right_one (G : Arch m K) : right 1 G = G := by
  funext v i j
  rw [right,map_one,Units.val_one,Matrix.mul_one]
  rfl

omit [NumberField K] in
theorem regular_right (g : GL (Fin m) K) {G : Arch m K} (hG : Regular G) :
    Regular (right g G) := by
  intro v
  change (Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero (hG v) (GeneralLinearGroup.det_ne_zero _)

end SelmerRank.CubicWeilUnfold
