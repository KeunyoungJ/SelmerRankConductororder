import SelmerRank.QuarticLocalChartMeasure
import SelmerRank.QuarticIntegralTopologicalMap

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {R : Type} [CommRing R]

def quarticChartMatrix0 (x : Fin 3→R) : Matrix (Fin 2) (Fin 2) R :=
  !![x 0,x 1;x 2,1]

def quarticChartMatrix1 (x : Fin 3→R) : Matrix (Fin 2) (Fin 2) R :=
  !![x 1,x 0;1,x 2]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticLocalChart0_det_unit (x : quarticLocalChart0 v) :
    IsUnit (quarticChartMatrix0 x.val).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [quarticChartMatrix0,Matrix.det_fin_two_of,mul_one,map_sub,map_mul]
  exact x.property

theorem quarticLocalChart1_det_unit (x : quarticLocalChart1 v) :
    IsUnit (quarticChartMatrix1 x.val).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  obtain ⟨ha,hc⟩ := x.property
  change IsLocalRing.residue (LocalIntegers v) (x.val 0)≠0 at ha
  change IsLocalRing.residue (LocalIntegers v) (x.val 2)=0 at hc
  rw [quarticChartMatrix1,Matrix.det_fin_two_of,mul_one,map_sub,map_mul,hc,mul_zero,zero_sub]
  exact neg_ne_zero.mpr ha

def quarticLocalChart0GL (x : quarticLocalChart0 v) : GL (Fin 2) (LocalIntegers v) :=
  GeneralLinearGroup.mk'' (quarticChartMatrix0 x.val) (quarticLocalChart0_det_unit v x)

def quarticLocalChart1GL (x : quarticLocalChart1 v) : GL (Fin 2) (LocalIntegers v) :=
  GeneralLinearGroup.mk'' (quarticChartMatrix1 x.val) (quarticLocalChart1_det_unit v x)

def quarticLocalUChartMap (x : quarticLocalChart0 v⊕quarticLocalChart1 v) : localQuarticU v :=
  ⟨localQuarticIntegralMap v (Sum.elim (quarticLocalChart0GL v) (quarticLocalChart1GL v) x),by
    change localQuarticIntegralMap v _∈(localQuarticU v : Set (LocalQuarticPGL v))
    rw [←localQuarticIntegralMap_range]
    exact Set.mem_range_self _⟩

theorem localQuarticIntegralMap_eq_of_scaled (g h : GL (Fin 2) (LocalIntegers v))
    (t : (LocalIntegers v)ˣ) (ht : h.val=(t:LocalIntegers v) • g.val) :
    localQuarticIntegralMap v h=localQuarticIntegralMap v g := by
  let φ := (LocalIntegers v).subtype
  have he : (GeneralLinearGroup.map φ h).val=φ (t:LocalIntegers v) • (GeneralLinearGroup.map φ g).val := by
    change h.val.map φ=φ (t:LocalIntegers v) • g.val.map φ
    rw [ht,Matrix.map_smul]
    · rfl
    · intro a
      change φ ((t:LocalIntegers v)*a)=φ (t:LocalIntegers v)*φ a
      exact map_mul φ _ _
  unfold localQuarticIntegralMap
  congr 1
  exact QuarticPoint.projective_mk_eq_of_smul (fun h=>t.ne_zero (Subtype.ext h)) he

theorem quarticLocalChart0_cover (g : GL (Fin 2) (LocalIntegers v)) (hd : IsUnit (g.val 1 1)) :
    ∃ x : quarticLocalChart0 v,localQuarticIntegralMap v (quarticLocalChart0GL v x)=localQuarticIntegralMap v g := by
  obtain ⟨u,hu⟩ := hd
  let t := u⁻¹
  let x : Fin 3→LocalIntegers v := ![(t:LocalIntegers v)*g.val 0 0,(t:LocalIntegers v)*g.val 0 1,
    (t:LocalIntegers v)*g.val 1 0]
  have ht : (t:LocalIntegers v)*g.val 1 1=1 := by
    rw [←hu]
    exact u.inv_mul
  have he : quarticChartMatrix0 x=(t:LocalIntegers v) • g.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix0,x,ht]
  have hunit : IsUnit (quarticChartMatrix0 x).det := by
    rw [he,Matrix.det_smul]
    exact (t.isUnit.pow _).mul g.det.isUnit
  have hx : x∈quarticLocalChart0 v := by
    have h' := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit
    rw [quarticChartMatrix0,Matrix.det_fin_two_of,mul_one,map_sub,map_mul] at h'
    exact h'
  refine ⟨⟨x,hx⟩,?_⟩
  exact localQuarticIntegralMap_eq_of_scaled v g (quarticLocalChart0GL v ⟨x,hx⟩) t he

theorem quarticLocalChart1_cover (g : GL (Fin 2) (LocalIntegers v)) (hd : ¬IsUnit (g.val 1 1)) :
    ∃ x : quarticLocalChart1 v,localQuarticIntegralMap v (quarticLocalChart1GL v x)=localQuarticIntegralMap v g := by
  let φ := IsLocalRing.residue (LocalIntegers v)
  have hd' : φ (g.val 1 1)=0 := by
    by_contra h
    exact hd ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hdet : φ g.val.det≠0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr g.det.isUnit
  have hc : φ (g.val 1 0)≠0 := by
    intro h
    apply hdet
    rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,hd',h,mul_zero,mul_zero,sub_zero]
  obtain ⟨u,hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hc
  let t := u⁻¹
  let x : Fin 3→LocalIntegers v := ![(t:LocalIntegers v)*g.val 0 1,(t:LocalIntegers v)*g.val 0 0,
    (t:LocalIntegers v)*g.val 1 1]
  have ht : (t:LocalIntegers v)*g.val 1 0=1 := by
    rw [←hu]
    exact u.inv_mul
  have he : quarticChartMatrix1 x=(t:LocalIntegers v) • g.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix1,x,ht]
  have hunit : IsUnit (quarticChartMatrix1 x).det := by
    rw [he,Matrix.det_smul]
    exact (t.isUnit.pow _).mul g.det.isUnit
  have hcx : φ (x 2)=0 := by
    change φ ((t:LocalIntegers v)*g.val 1 1)=0
    rw [map_mul,hd',mul_zero]
  have hax : φ (x 0)≠0 := by
    have h' := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit
    rw [quarticChartMatrix1,Matrix.det_fin_two_of,mul_one,map_sub,map_mul,hcx,mul_zero,zero_sub,neg_ne_zero] at h'
    exact h'
  have hx : x∈quarticLocalChart1 v := ⟨hax,hcx⟩
  refine ⟨⟨x,hx⟩,?_⟩
  exact localQuarticIntegralMap_eq_of_scaled v g (quarticLocalChart1GL v ⟨x,hx⟩) t he

theorem quarticLocalUChartMap_surjective : Function.Surjective (quarticLocalUChartMap v) := by
  intro u
  have hu : u.val∈Set.range (localQuarticIntegralMap v) := by rw [localQuarticIntegralMap_range]; exact u.property
  obtain ⟨g,hg⟩ := hu
  by_cases hd : IsUnit (g.val 1 1)
  · obtain ⟨x,hx⟩ := quarticLocalChart0_cover v g hd
    exact ⟨Sum.inl x,Subtype.ext (hx.trans hg)⟩
  · obtain ⟨x,hx⟩ := quarticLocalChart1_cover v g hd
    exact ⟨Sum.inr x,Subtype.ext (hx.trans hg)⟩

end SelmerRank
