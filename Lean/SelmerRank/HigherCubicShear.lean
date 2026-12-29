import SelmerRank.CubicInvariantTransform
import SelmerRank.CubicPointCoordinates
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Explicit shear of the ternary cubic and its integral invariants. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [Infinite F]

def shear01 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0, a 1+3*t*a 0, a 2, a 3+2*t*a 1+3*t^2*a 0, a 4+2*t*a 2, a 5,
    a 6+t*a 3+t^2*a 1+t^3*a 0, a 7+t*a 4+t^2*a 2, a 8+t*a 5, a 9]

theorem shear01_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 0 1 t)).coordinates = shear01 f.coordinates t := by
  have he : f.transform (transvection 0 1 t) = TernaryCubic.ofCoordinates (shear01 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear01]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear01_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear01 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear01]
  ring

omit [Infinite F] in
theorem shear01_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear01 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear01]
  ring


def shear02 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0, a 1, a 2+3*t*a 0, a 3, a 4+2*t*a 1,
    a 5+2*t*a 2+3*t^2*a 0, a 6, a 7+t*a 3, a 8+t*a 4+t^2*a 1, a 9+t*a 5+t^2*a 2+t^3*a 0]

theorem shear02_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 0 2 t)).coordinates = shear02 f.coordinates t := by
  have he : f.transform (transvection 0 2 t) = TernaryCubic.ofCoordinates (shear02 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear02]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear02_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear02 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear02]
  ring

omit [Infinite F] in
theorem shear02_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear02 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear02]
  ring


def shear10 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0+t*a 1+t^2*a 3+t^3*a 6, a 1+2*t*a 3+3*t^2*a 6, a 2+t*a 4+t^2*a 7, a 3+3*t*a 6, a 4+2*t*a 7,
    a 5+t*a 8, a 6, a 7, a 8, a 9]

theorem shear10_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 1 0 t)).coordinates = shear10 f.coordinates t := by
  have he : f.transform (transvection 1 0 t) = TernaryCubic.ofCoordinates (shear10 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear10]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear10_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear10 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear10]
  ring

omit [Infinite F] in
theorem shear10_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear10 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear10]
  ring


def shear12 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0, a 1, a 2+t*a 1, a 3, a 4+2*t*a 3,
    a 5+t*a 4+t^2*a 3, a 6, a 7+3*t*a 6, a 8+2*t*a 7+3*t^2*a 6, a 9+t*a 8+t^2*a 7+t^3*a 6]

theorem shear12_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 1 2 t)).coordinates = shear12 f.coordinates t := by
  have he : f.transform (transvection 1 2 t) = TernaryCubic.ofCoordinates (shear12 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear12]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear12_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear12 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear12]
  ring

omit [Infinite F] in
theorem shear12_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear12 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear12]
  ring


def shear20 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0+t*a 2+t^2*a 5+t^3*a 9, a 1+t*a 4+t^2*a 8, a 2+2*t*a 5+3*t^2*a 9, a 3+t*a 7, a 4+2*t*a 8,
    a 5+3*t*a 9, a 6, a 7, a 8, a 9]

theorem shear20_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 2 0 t)).coordinates = shear20 f.coordinates t := by
  have he : f.transform (transvection 2 0 t) = TernaryCubic.ofCoordinates (shear20 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear20]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear20_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear20 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear20]
  ring

omit [Infinite F] in
theorem shear20_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear20 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear20]
  ring


def shear21 (a : Fin 10 → F) (t : F) : Fin 10 → F :=
  ![a 0, a 1+t*a 2, a 2, a 3+t*a 4+t^2*a 5, a 4+2*t*a 5,
    a 5, a 6+t*a 7+t^2*a 8+t^3*a 9, a 7+2*t*a 8+3*t^2*a 9, a 8+3*t*a 9, a 9]

theorem shear21_coordinates (f : TernaryCubic F) (t : F) :
    (f.transform (transvection 2 1 t)).coordinates = shear21 f.coordinates t := by
  have he : f.transform (transvection 2 1 t) = TernaryCubic.ofCoordinates (shear21 f.coordinates t) := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,det_transvection_of_ne _ _ (by decide),
      TernaryCubic.evalAt_ofCoordinates,←TernaryCubic.ofCoordinates_coordinates f,
      TernaryCubic.evalAt_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    simp [transvection,shear21]
    ring
  rw [he,TernaryCubic.coordinates_ofCoordinates]

omit [Infinite F] in
theorem shear21_c4 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c4 (shear21 a t) = ternaryCubic_c4 a := by
  simp [ternaryCubic_c4,shear21]
  ring

omit [Infinite F] in
theorem shear21_c6 (a : Fin 10 → F) (t : F) :
    ternaryCubic_c6 (shear21 a t) = ternaryCubic_c6 a := by
  simp [ternaryCubic_c6,shear21]
  ring



theorem cubic_invariants (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) (hg : g.det ≠ 0) :
    ternaryCubic_c4 (f.transform g).coordinates = ternaryCubic_c4 f.coordinates ∧
      ternaryCubic_c6 (f.transform g).coordinates = ternaryCubic_c6 f.coordinates := by
  let P (g : Matrix (Fin 3) (Fin 3) F) := ∀ f : TernaryCubic F,
    ternaryCubic_c4 (f.transform g).coordinates = ternaryCubic_c4 f.coordinates ∧
      ternaryCubic_c6 (f.transform g).coordinates = ternaryCubic_c6 f.coordinates
  have hP : P g := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g hg
    · intro d hd f
      rw [Matrix.det_diagonal] at hd
      rw [cubicDiagonal_transform,ternaryCubic_c4_scale,ternaryCubic_c6_scale,cubicDiagonal_c4,cubicDiagonal_c6,
        ←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_pow,one_mul,one_mul]
      exact ⟨rfl,rfl⟩
    · intro t f
      obtain ⟨i,j,hij,c⟩ := t
      change ternaryCubic_c4 (f.transform (transvection i j c)).coordinates = _ ∧
        ternaryCubic_c6 (f.transform (transvection i j c)).coordinates = _
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨(congrArg ternaryCubic_c4 (shear01_coordinates f c)).trans (shear01_c4 _ _),
          (congrArg ternaryCubic_c6 (shear01_coordinates f c)).trans (shear01_c6 _ _)⟩
      · exact ⟨(congrArg ternaryCubic_c4 (shear02_coordinates f c)).trans (shear02_c4 _ _),
          (congrArg ternaryCubic_c6 (shear02_coordinates f c)).trans (shear02_c6 _ _)⟩
      · exact ⟨(congrArg ternaryCubic_c4 (shear10_coordinates f c)).trans (shear10_c4 _ _),
          (congrArg ternaryCubic_c6 (shear10_coordinates f c)).trans (shear10_c6 _ _)⟩
      · exact ⟨(congrArg ternaryCubic_c4 (shear12_coordinates f c)).trans (shear12_c4 _ _),
          (congrArg ternaryCubic_c6 (shear12_coordinates f c)).trans (shear12_c6 _ _)⟩
      · exact ⟨(congrArg ternaryCubic_c4 (shear20_coordinates f c)).trans (shear20_c4 _ _),
          (congrArg ternaryCubic_c6 (shear20_coordinates f c)).trans (shear20_c6 _ _)⟩
      · exact ⟨(congrArg ternaryCubic_c4 (shear21_coordinates f c)).trans (shear21_c4 _ _),
          (congrArg ternaryCubic_c6 (shear21_coordinates f c)).trans (shear21_c6 _ _)⟩
    · intro g h _ _ hg hh f
      rw [←TernaryCubic.transform_mul]
      exact ⟨(hh (f.transform g)).1.trans (hg f).1,(hh (f.transform g)).2.trans (hg f).2⟩
  exact hP f

theorem cubic_discriminant_invariant {K : Type} [Field K] [NumberField K] (v : FinitePrime K) :
    FisherCubicDiscriminantInvariant v := by
  intro f g hg
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have he := cubic_invariants f g hg
  rw [TernaryCubic.discriminant,TernaryCubic.discriminant,
    ternaryCubic_discriminant_invariants,ternaryCubic_discriminant_invariants,he.1,he.2]

end SelmerRank.HigherRecord
