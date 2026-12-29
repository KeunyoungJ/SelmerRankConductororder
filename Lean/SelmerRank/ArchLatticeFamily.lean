import SelmerRank.ArchCoordinates
import SelmerRank.BarroeroWidmer

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev ArchLatticeParameters (K : Type) [Field K] [NumberField K] :=
  ℝ × ℝ × ArchPair K

def translatedArchPoint (K : Type) [Field K] [NumberField K] :
    (ArchLatticeParameters K × (ArchCoordIndex K → ℝ)) →ₗ[ℝ] ArchPair K :=
  (archCoordinates K).symm.toLinearMap.comp (LinearMap.snd ℝ _ _) +
    (LinearMap.snd ℝ ℝ (ArchPair K)).comp ((LinearMap.snd ℝ ℝ (ℝ × ArchPair K)).comp (LinearMap.fst ℝ _ _))

def archLatticeFamily (x : ArchLatticeParameters K × (ArchCoordIndex K → ℝ)) : Prop :=
  translatedArchPoint K x ∈ archConductorCut x.1.1 x.1.2.1

theorem archLatticeFamily_definable : RealExpRegion _ (archLatticeFamily (K := K)) := by
  let p := translatedArchPoint K
  let z : (ArchLatticeParameters K × (ArchCoordIndex K → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (ℝ × ArchPair K)).comp (LinearMap.fst ℝ _ _)
  let w : (ArchLatticeParameters K × (ArchCoordIndex K → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (ArchPair K)).comp ((LinearMap.snd ℝ ℝ (ℝ × ArchPair K)).comp (LinearMap.fst ℝ _ _))
  exact (archDomain_definable.comp p).and
    ((RealExpRegion.lt (archHeight_definable.comp p) (RealExpScalar.linear z)).and
      (RealExpRegion.lt ((archHeight_definable.comp p).mul (archRatio_definable.comp p))
        (RealExpScalar.linear w)))

theorem archShell_anisotropic_box : ∃ R : ℝ, 1 ≤ R ∧ ∀ Z : ℝ, 0 < Z →
    ∀ p ∈ archShell (K := K) Z univ,
      ‖p.1‖ ≤ R*Z^(1/(3*(Module.finrank ℚ K:ℝ))) ∧
      ‖p.2‖ ≤ R*Z^(1/(2*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨R,hR,hb⟩ := archShell_box_bound (K := K) (by norm_num : (0:ℝ)<1)
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro Z hZ p hp
  let q := radialDilation Z⁻¹ p
  have hq : q ∈ archShell 1 univ := by
    refine ⟨(radialDilation_domain _ (inv_pos.mpr hZ) p).mpr hp.1,?_,mem_univ _⟩
    rw [radialDilation_height _ (inv_pos.mpr hZ),← div_eq_inv_mul,div_lt_one hZ]
    exact hp.2.1
  have he : p = radialDilation Z q := by
    rw [show q = radialDilation Z⁻¹ p from rfl,radialDilation_mul _ _ hZ (inv_pos.mpr hZ),mul_inv_cancel₀ hZ.ne']
    simp [radialDilation]
  have hqn := hb q hq
  have hq1 : ‖q.1‖ ≤ max 1 R := (le_max_left _ _).trans (hqn.trans (le_max_right _ _))
  have hq2 : ‖q.2‖ ≤ max 1 R := (le_max_right _ _).trans (hqn.trans (le_max_right _ _))
  rw [he]
  change ‖(Z^(1/(3*(Module.finrank ℚ K:ℝ)))) • q.1‖ ≤ _ ∧
    ‖(Z^(1/(2*(Module.finrank ℚ K:ℝ)))) • q.2‖ ≤ _
  rw [_root_.norm_smul,_root_.norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hZ.le _),abs_of_nonneg (Real.rpow_nonneg hZ.le _),mul_comm (max 1 R),
    mul_comm (max 1 R)]
  exact ⟨mul_le_mul_of_nonneg_left hq1 (by positivity),mul_le_mul_of_nonneg_left hq2 (by positivity)⟩

def archCoordRadius (R Z : ℝ) (i : ArchCoordIndex K) : ℝ :=
  match i with
  | Sum.inl _ => R*Z^(1/(3*(Module.finrank ℚ K:ℝ)))
  | Sum.inr _ => R*Z^(1/(2*(Module.finrank ℚ K:ℝ)))

theorem archLatticeFamily_box : ∃ R : ℝ, 1 ≤ R ∧ ∀ (Z W : ℝ) (t : ArchPair K), 0 < Z →
    ∀ x : ArchCoordIndex K → ℝ, archLatticeFamily ((Z,W,t),x) →
      ∀ i, -(archCoordinates K t i)-archCoordRadius R Z i ≤ x i ∧
        x i ≤ -(archCoordinates K t i)+archCoordRadius R Z i := by
  obtain ⟨R,hR,hb⟩ := archShell_anisotropic_box (K := K)
  refine ⟨R,hR,?_⟩
  intro Z W t hZ x hx i
  let p := translatedArchPoint K ((Z,W,t),x)
  have he : archCoordinates K p = x+archCoordinates K t := by
    change archCoordinates K ((archCoordinates K).symm x+t) = _
    rw [map_add,(archCoordinates K).apply_symm_apply]
  have hb' := hb Z hZ p ⟨hx.1,hx.2.1,mem_univ _⟩
  have h : |archCoordinates K p i| ≤ archCoordRadius R Z i := by
    cases i with
    | inl i => exact (archCoordinates_left_bound p i).trans hb'.1
    | inr i => exact (archCoordinates_right_bound p i).trans hb'.2
  rw [he,Pi.add_apply,abs_le] at h
  constructor <;> linarith [h.1,h.2]

theorem archLatticeFamily_bounded (t : ArchLatticeParameters K) :
    Bornology.IsBounded {x : ArchCoordIndex K → ℝ | archLatticeFamily (t,x)} := by
  rcases t with ⟨Z,W,t⟩
  by_cases hZ : 0 < Z
  · obtain ⟨R,hR,hb⟩ := archLatticeFamily_box (K := K)
    apply (isCompact_univ_pi (fun i : ArchCoordIndex K => isCompact_Icc
      (a := -(archCoordinates K t i)-archCoordRadius R Z i)
      (b := -(archCoordinates K t i)+archCoordRadius R Z i))).isBounded.subset
    intro x hx i _
    exact hb Z W t hZ x hx i
  · have he : {x : ArchCoordIndex K → ℝ | archLatticeFamily ((Z,W,t),x)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hZ ((archPairHeight_nonneg _).trans_lt hx.2.1)
    rw [he]
    exact Bornology.isBounded_empty

end SelmerRank
