import SelmerRank.QuarticLocalChartVolumes
import SelmerRank.LocalVectorResidueMass

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localResidueField_fiber_measurable (a : LocalResidue v) :
    MeasurableSet (IsLocalRing.residue (LocalIntegers v) ⁻¹' {a}) := by
  obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective (R:=LocalIntegers v) a
  have he : IsLocalRing.residue (LocalIntegers v) ⁻¹' {a}=
      Ideal.Quotient.mk (localResidueIdeal v 1) ⁻¹' {Ideal.Quotient.mk (localResidueIdeal v 1) x} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,←hx,Ideal.Quotient.eq,localResidueIdeal_one]
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff]
  rw [he]
  exact (localResidue_fiber_open v 1 _).measurableSet

theorem localVectorResidueField_fiber_measurable (n : ℕ) (a : Fin n→LocalResidue v) :
    MeasurableSet (localVectorResidueField v n ⁻¹' {a}) := by
  have he : localVectorResidueField v n ⁻¹' {a}=Set.pi Set.univ
      (fun i=>IsLocalRing.residue (LocalIntegers v) ⁻¹' {a i}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [he]
  exact MeasurableSet.pi (Set.to_countable _) fun i _=>localResidueField_fiber_measurable v (a i)

theorem localVectorResidueField_preimage_mass (n : ℕ) (S : Set (Fin n→LocalResidue v)) :
    (localVectorHaar v n).real (localVectorResidueField v n ⁻¹' S)=Nat.card S/primeNorm v^n := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite _
  have he : localVectorResidueField v n ⁻¹' S=⋃ a : S,localVectorResidueField v n ⁻¹' {a.val} := by ext x; simp
  rw [he,measureReal_iUnion_fintype (fun a b hab=>(Set.disjoint_singleton.mpr
    (fun h=>hab (Subtype.ext h))).preimage _) (fun a=>localVectorResidueField_fiber_measurable v n a.val)]
  simp_rw [localVectorResidueField_fiber_mass]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card,mul_one_div]

theorem quarticLocalChart0_volume :
    (localVectorHaar v 3).real (quarticLocalChart0 v)=1-(primeNorm v)⁻¹ := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  rw [quarticLocalChart0,localVectorResidueField_preimage_mass,quarticResidueChart0_card]
  have hq : (Fintype.card (LocalResidue v):ℝ)=primeNorm v := by
    rw [←Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  have hpos : 0<primeNorm v := primeNorm_pos v
  have hq1 : 1≤Fintype.card (LocalResidue v) := Fintype.card_pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq1,Nat.cast_one,hq]
  field_simp

theorem quarticLocalChart1_volume :
    (localVectorHaar v 3).real (quarticLocalChart1 v)=(1-(primeNorm v)⁻¹)/primeNorm v := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  rw [quarticLocalChart1,localVectorResidueField_preimage_mass,quarticResidueChart1_card]
  have hq : (Fintype.card (LocalResidue v):ℝ)=primeNorm v := by
    rw [←Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  have hpos : 0<primeNorm v := primeNorm_pos v
  have hq1 : 1≤Fintype.card (LocalResidue v) := Fintype.card_pos
  rw [Nat.cast_mul,Nat.cast_sub hq1,Nat.cast_one,hq]
  field_simp

theorem quarticLocalChart_volume_sum :
    (localVectorHaar v 3).real (quarticLocalChart0 v)+(localVectorHaar v 3).real (quarticLocalChart1 v)=
      1-(primeNorm v)⁻¹^2 := by
  rw [quarticLocalChart0_volume,quarticLocalChart1_volume]
  ring

end SelmerRank
