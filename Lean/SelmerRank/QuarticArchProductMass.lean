import SelmerRank.QuarticArchCompletionMass

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Matrix NumberField MulAction
open scoped Classical MatrixGroups BigOperators ENNReal NumberField

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]
local instance archProductCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def archStabilizerEquiv (r : QuarticArchSpace K) :
    stabilizer (QuarticArchGroup K) r ≃
      (∀ v : InfinitePlace K, stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ (r v)) where
  toFun s v := ⟨s.val v,congrFun s.property v⟩
  invFun t := ⟨fun v => (t v).val,funext fun v => (t v).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (W : ∀ v : InfinitePlace K, WeierstrassCurve v.Completion)
  [∀ v, (W v).IsShortNF] [∀ v, (W v).IsElliptic]

abbrev ArchOrbit := ∀ v : InfinitePlace K, SolubleOrbit (W v)

def archTuple (r : ∀ v : InfinitePlace K, SolubleOrbit (W v) → SolubleFiber (W v))
    (o : ArchOrbit W) : QuarticArchSpace K := fun v => (r v (o v)).val.val

theorem archOrbit_finite : Finite (ArchOrbit W) := by
  let (v : InfinitePlace K) : Finite (SolubleOrbit (W v)) :=
    (solubleOrbit_mass_infinitePlace v (W v)).1
  unfold ArchOrbit
  infer_instance

/-- Each index o records one local orbit at every infinite place.
Stabilizer size is constant in each fiber, so the mass formula applies
to any choice of sections r independently of their scale. -/
theorem solubleOrbit_mass_arch
    (r : ∀ v : InfinitePlace K, SolubleOrbit (W v) → SolubleFiber (W v)) :
    (∑ᶠ o : ArchOrbit W,
      (1:ℝ)/Nat.card (stabilizer (QuarticArchGroup K) (archTuple W r o))) =
        1/2^(Module.finrank ℚ K) := by
  let (v : InfinitePlace K) : Fintype (SolubleOrbit (W v)) :=
    @Fintype.ofFinite _ (solubleOrbit_mass_infinitePlace v (W v)).1
  let w (v : InfinitePlace K) (o : SolubleOrbit (W v)) :=
    (1:ℝ)/Nat.card (stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ (r v o).val.val)
  have hw (v : InfinitePlace K) : (∑ o, w v o) = (1:ℝ)/2^v.mult := by
    have hh := (solubleOrbit_mass_infinitePlace v (W v)).2
    rw [finsum_eq_sum_of_fintype] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro o _
    unfold w
    rw [solubleStabilizer_card (W v),solubleStabilizer_card (W v)]
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ o : ArchOrbit W, ∏ v, w v (o v) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [Nat.card_congr (archStabilizerEquiv (archTuple W r o)),Nat.card_pi,
        Nat.cast_prod]
      unfold w
      rw [Finset.prod_div_distrib,Finset.prod_const_one]
      rfl
    _ = ∏ v : InfinitePlace K, ∑ o, w v o := (Fintype.prod_sum w).symm
    _ = _ := by
      simp_rw [hw]
      rw [Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]

theorem solubleOrbit_mass_arch_ennreal
    (r : ∀ v : InfinitePlace K, SolubleOrbit (W v) → SolubleFiber (W v)) :
    (∑' o : ArchOrbit W,
      (Nat.card (stabilizer (QuarticArchGroup K) (archTuple W r o)):ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (1/2^(Module.finrank ℚ K)) := by
  let : Finite (ArchOrbit W) := archOrbit_finite W
  let : Fintype (ArchOrbit W) := Fintype.ofFinite _
  rw [←solubleOrbit_mass_arch W r,finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_congr rfl
  intro o _
  let T := stabilizer (QuarticArchGroup K) (archTuple W r o)
  let : Finite T := (quarticArchStabilizer_bound _ (fun v => (r v (o v)).val.property.2.2)).1
  have hpos : (0:ℝ) < Nat.card T := by exact_mod_cast Nat.card_pos (α:=T)
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

end SelmerRank.QuarticPoint
