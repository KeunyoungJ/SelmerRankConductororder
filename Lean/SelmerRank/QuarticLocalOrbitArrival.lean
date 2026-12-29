import SelmerRank.QuarticGeneralKummerOrbits
import SelmerRank.QuarticAdelicLocalFactors

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance localOrbitArrivalCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

/-- Every soluble nonsingular local orbit with integral normalized invariants
has an integral coefficient representative. No rational global source is needed. -/
theorem quarticLocalOrbit_integral_arrival (f : BinaryQuartic (LocalField v))
    (hn : f.nonsingular) (hs : quarticLocalSoluble f)
    (hA : localValuation v f.normalizedA≤1) (hB : localValuation v f.normalizedB≤1) :
    ∃ g : LocalQuarticPGL v,(g • f).IsLocalIntegral v := by
  obtain ⟨g,hg,he⟩ := quarticLocalSoluble_normalForm f hn hs
  rcases he with he|⟨x,y,hxy,he⟩
  · let G := GeneralLinearGroup.mkOfDetNeZero g hg
    refine ⟨op (ProjGenLinGroup.mk G),?_⟩
    rw [quarticProjective_smul_mk]
    change (f.transform g).IsLocalIntegral v
    rw [he]
    refine ⟨by simp [trivialQuartic],localValuation_nat_le v 4,by simp [trivialQuartic],?_,?_⟩
    · change localValuation v (4*f.normalizedA)≤1
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (localValuation_nat_le v 4)).trans hA
    · change localValuation v (4*f.normalizedB)≤1
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (localValuation_nat_le v 4)).trans hB
  · obtain ⟨g',hg',hi⟩ := pointQuartic_has_integral_transform v f.normalizedA f.normalizedB x y hA hB hxy
    let G := GeneralLinearGroup.mkOfDetNeZero (g*g') (by rw [det_mul]; exact mul_ne_zero hg hg')
    refine ⟨op (ProjGenLinGroup.mk G),?_⟩
    rw [quarticProjective_smul_mk]
    change (f.transform (g*g')).IsLocalIntegral v
    rwa [←BinaryQuartic.transform_mul,he]

theorem quarticLocalOrbit_admissible_finite_nonempty (f : BinaryQuartic (LocalField v))
    (hn : f.nonsingular) (hs : quarticLocalSoluble f)
    (hA : localValuation v f.normalizedA≤1) (hB : localValuation v f.normalizedB≤1) :
    Finite (LocalQuarticAdmissible v f) ∧ Nonempty (LocalQuarticAdmissible v f) := by
  obtain ⟨g,hg⟩ := quarticLocalOrbit_integral_arrival v f hn hs hA hB
  exact ⟨localQuarticAdmissible_finite_of_arrival v f hn g hg,
    ⟨admissibleCosetMk (localQuarticU v) f id (fun x=>x.IsLocalIntegral v) g hg⟩⟩

theorem quarticLocalOrbit_arrivalWeight (c : ℤ) (f : BinaryQuartic (LocalField v))
    (hs : quarticLocalSoluble f) (hA : localValuation v f.normalizedA≤1)
    (hB : localValuation v f.normalizedB≤1) (hc : quarticPlaceContent v f=c)
    (g : LocalQuarticPGL v) (hg : (g • f).IsLocalIntegral v) :
    quarticPlaceWeight v c (g • f)=1/Nat.card (LocalQuarticAdmissible v f) := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have he : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  have h : (g • f).normalizedA=f.normalizedA ∧ (g • f).normalizedB=f.normalizedB := by
    rw [←he,quarticProjective_smul_mk]
    exact ⟨(f.normalized_transform a.val a.det_ne_zero).1,
      (f.normalized_transform a.val a.det_ne_zero).2.1⟩
  have hc' : quarticPlaceContent v (g • f)=c := by
    unfold quarticPlaceContent at hc ⊢
    rwa [h.1,h.2]
  rw [quarticPlaceWeight,ite_eq_left ⟨hg,h.1.symm ▸ hA,h.2.symm ▸ hB,hc',
    (quarticLocalSoluble_projective_iff v f g).mpr hs⟩,
    Nat.card_congr (AdmissibleCoset.translateEquiv (localQuarticU v) g f (fun x=>x.IsLocalIntegral v))]

end SelmerRank
