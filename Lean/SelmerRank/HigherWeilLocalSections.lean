import SelmerRank.HigherWeilLocalCharts
import SelmerRank.PfaffianWeilSectionDet

/-! Both distinguished sections have the stated derivative at every
parameter. Their local volume factors are the absolute values of fixed
nonzero rational numbers, independently of the parameter and the group
element. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory Set NumberField Matrix TrivSqZeroExt
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilLocalSections
open HigherWeilJet HigherWeilPatchVolume HigherWeilLocalCharts

section Derivative
variable {F : Type} [NontriviallyNormedField F] {n : ℕ}

theorem strict
    (s : {R : Type} → [CommRing R] → R → R → Fin n → R)
    (hs : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R),
      (fun i => φ (s A B i)) = s (φ A) (φ B))
    (U : Matrix (Fin n) (Fin 2) F)
    (hd : ∀ (A B : F) (u : Fin 2 → F), dualVector (s A B) (U *ᵥ u) =
      s (inl A + inr (u 0) : TrivSqZeroExt F F) (inl B + inr (u 1))) (z : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin n → F),
      HasStrictFDerivAt (fun y : Fin 2 → F => s (y 0) (y 1)) L z ∧ ∀ u, L u = U *ᵥ u := by
  let p := s (coordinate z 0) (coordinate z 1)
  obtain ⟨L,hL,he⟩ := derivative p
  refine ⟨L,?_,?_⟩
  · have h : (fun y i => value y (p i)) = (fun y : Fin 2 → F => s (y 0) (y 1)) :=
      funext fun y => hs (value y) (coordinate z 0) (coordinate z 1)
    exact h ▸ hL
  · intro u
    have hc (i : Fin 2) : dual u (coordinate z i) =
        (inl (z i) + inr (u i) : TrivSqZeroExt F F) :=
      (inl_fst_add_inr_snd_eq (dual u (coordinate z i))).symm
    have h := hs (dual u) (coordinate z 0) (coordinate z 1)
    rw [hc,hc,←hd] at h
    funext i
    rw [he]
    exact congrArg TrivSqZeroExt.snd (congrFun h i)

end Derivative

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

open QuadricWeilCalibration in
theorem four_section (g : QuadricWeilGroup.GroupFour F) (z : Fin 2 → F) :
    Around v (QuadricLocalHaar.groupHaar v)
      (HigherWeilPatchVolume.orbit (WeilPairAction.four F).act
        (fun y => SectionKernel.quadricSection (y 0) (y 1))) (sectionJacobian : F) g z := by
  obtain ⟨L,hL,hU⟩ := strict (@SectionKernel.quadricSection) (@quadricSection_map)
    quadricSectionDirections quadricSection_dual z
  exact four_chart v g _ z L hL _ hU (section_rightInverse (z 0) (z 1))

open PfaffianWeilSection in
theorem five_section (g : PfaffianWeilGroup.GroupFive F) (z : Fin 2 → F) :
    Around v (PfaffianLocalHaar.groupHaar v)
      (HigherWeilPatchVolume.orbit (WeilPairAction.five F).act
        (fun y => SectionKernel.pfaffianSection (y 0) (y 1))) (sectionJacobian : F) g z := by
  obtain ⟨L,hL,hU⟩ := strict (@SectionKernel.pfaffianSection) (@pfaffianSection_map)
    pfaffianSectionDirections pfaffianSection_dual z
  have h := five_chart v g _ z L hL _ hU rfl
    (pfaffianAugment_section_det_ne (z 0) (z 1) (by norm_num))
  rw [PfaffianWeilTangent.augment_det,calibrated,mul_comm,mul_div_cancel_right₀ _ (by norm_num : (5:F) ≠ 0)] at h
  exact h

end SelmerRank.HigherWeilLocalSections
