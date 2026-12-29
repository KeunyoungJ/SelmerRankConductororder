import SelmerRank.HigherArchAction
import SelmerRank.QuadricLocalHaar
import SelmerRank.PfaffianLocalHaar
import SelmerRank.CubicLocalChange

/-! The norm of the representation determinant is a positive character
of the actual quotient group. It is trivial at every place. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory Set NumberField Matrix
open scoped Classical NumberField ENNReal NNReal

namespace SelmerRank.HigherWeilRepresentation
open WeilPairAction HigherSiegel

variable {F N G : Type} [NormedField F] [Group N] [Group G] {m n k d : ℕ}
    (C : Chart F N G m n k d)
    (hact : ∀ g x, matrix C g *ᵥ x = C.act g x)

def repr (h : ∀ g x, matrix C g *ᵥ x = C.act g x) : G →* Matrix (Fin d) (Fin d) F where
  toFun g := matrix C g
  map_one' := by
    apply Matrix.ext
    intro i j
    have he := congrFun (h 1 (Pi.single j 1)) i
    rw [C.act_one,mulVec_single_one] at he
    simpa [Matrix.col,Pi.single_apply,Matrix.one_apply] using he
  map_mul' g u := by
    apply Matrix.ext
    intro i j
    change C.act (g*u) (Pi.single j 1) i = _
    rw [C.act_mul,←h g]
    rfl

def modulus (h : ∀ g x, matrix C g *ᵥ x = C.act g x) : G →* ℝ≥0 where
  toFun g := ‖(repr C h g).det‖₊
  map_one' := by simp
  map_mul' g u := by rw [map_mul,det_mul,nnnorm_mul]

variable [CharZero F]

omit [CharZero F] in
theorem four_act (g : QuadricWeilGroup.GroupFour F) (x : Fin 20 → F) :
    matrix (four F) g *ᵥ x = (four F).act g x :=
  matrix_act (four F) quadricActionMatrix (fun s t y => quadricActionMatrix_field y s t) g x

theorem five_act (g : PfaffianWeilGroup.GroupFive F) (x : Fin 50 → F) :
    matrix (five F) g *ᵥ x = (five F).act g x :=
  matrix_act (five F) pfaffianActionMatrix (fun s t y => pfaffianActionMatrix_field y s t) g x

theorem four_det (g : QuadricWeilGroup.GroupFour F) : ‖(matrix (four F) g).det‖ = 1 :=
  congrArg (fun r : ℝ≥0 => (r : ℝ))
    (QuadricLocalHaar.character_trivial (modulus (four F) four_act) g)

theorem five_det (g : PfaffianWeilGroup.GroupFive F) : ‖(matrix (five F) g).det‖ = 1 :=
  congrArg (fun r : ℝ≥0 => (r : ℝ))
    (PfaffianLocalHaar.character_trivial (modulus (five F) five_act) g)

section FinitePlace
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "L" => LocalField v

theorem action_equiv (C : Chart L N G m n k d)
    (ha : ∀ g x, matrix C g *ᵥ x = C.act g x)
    (hd : ∀ g, ‖(matrix C g).det‖ = 1) (g : G) :
    ∃ e : (Fin d → L) ≃ₜ (Fin d → L), (∀ x, e x = C.act g x) ∧
      ∀ S, localFieldVectorHaar v d (e '' S) = localFieldVectorHaar v d S := by
  have hu : IsUnit (LinearMap.det (matrix C g).toLin') := by
    rw [LinearMap.det_toLin',isUnit_iff_ne_zero]
    exact norm_ne_zero_iff.mp ((hd g).trans_ne one_ne_zero)
  let e := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he (x : Fin d → L) : e x = matrix C g *ᵥ x := LinearMap.equivOfIsUnitDet_apply hu x
  refine ⟨e.toHomeomorph,fun x => (he x).trans (ha g x),?_⟩
  intro S
  have ht : ‖e.toContinuousLinearMap.det‖ = 1 := by
    change ‖LinearMap.det e.toContinuousLinearMap.toLinearMap‖ = 1
    rw [show e.toContinuousLinearMap.toLinearMap = (matrix C g).toLin' from LinearMap.ext he,
      LinearMap.det_toLin',hd]
  have hm := CubicLocalChange.linear_mass v e.toContinuousLinearMap
    (norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)) S
  rw [ht,ENNReal.ofReal_one,one_mul] at hm
  exact hm

end FinitePlace

end SelmerRank.HigherWeilRepresentation
