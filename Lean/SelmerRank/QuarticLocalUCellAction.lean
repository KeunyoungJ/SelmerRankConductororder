import SelmerRank.QuarticLocalUResidueCells

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Set
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticLocalUCellAction0 (n : ℕ) (hn : 1≤n)
    (a : quarticLocalChartResidues v n quarticResidueChart0)
    (f : BinaryQuartic (LocalField v)) :
    (fun x=>f.transform (quarticLocalUFieldMatrix v false x)) ''
      quarticLocalUFieldBall v n a.val =
    (fun u : localQuarticU v=>u.val • f) ''
      quarticLocalUPiece v n (quarticLocalResidueCellIndex v n (Sum.inl a)) := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hx' : x∈quarticLocalChart0 v := by
      have hmem : x∈⋃ r : quarticLocalChartResidues v n quarticResidueChart0,
          localVectorResidue v 3 n ⁻¹' {r.val} := Set.mem_iUnion.mpr ⟨a,hx⟩
      rw [(quarticLocalChartResidues_partition v n hn quarticResidueChart0).1] at hmem
      exact hmem
    let y : quarticLocalChart0 v := ⟨x,hx'⟩
    refine ⟨quarticLocalUChartMap v (Sum.inl y),?_,?_⟩
    · change quarticLocalUCode v n (quarticLocalUChartMap v (Sum.inl y))=Sum.inl a.val
      rw [quarticLocalUCode_apply_chart]
      exact congrArg Sum.inl hx
    · simp only [quarticLocalChart0_transform,quarticLocalUFieldMatrix_apply0]
      rfl
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := quarticLocalUChartMap_surjective v u
    change quarticLocalUCode v n (quarticLocalUChartMap v x)=Sum.inl a.val at hu
    rw [quarticLocalUCode_apply_chart] at hu
    cases x with
    | inl x =>
      refine ⟨quarticLocalUFieldVector v x.val,⟨x.val,Sum.inl.inj hu,rfl⟩,?_⟩
      simp only [quarticLocalChart0_transform,quarticLocalUFieldMatrix_apply0]
    | inr x => cases hu

theorem quarticLocalUCellAction1 (n : ℕ) (hn : 1≤n)
    (a : quarticLocalChartResidues v n quarticResidueChart1)
    (f : BinaryQuartic (LocalField v)) :
    (fun x=>f.transform (quarticLocalUFieldMatrix v true x)) ''
      quarticLocalUFieldBall v n a.val =
    (fun u : localQuarticU v=>u.val • f) ''
      quarticLocalUPiece v n (quarticLocalResidueCellIndex v n (Sum.inr a)) := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hx' : x∈quarticLocalChart1 v := by
      have hmem : x∈⋃ r : quarticLocalChartResidues v n quarticResidueChart1,
          localVectorResidue v 3 n ⁻¹' {r.val} := Set.mem_iUnion.mpr ⟨a,hx⟩
      rw [(quarticLocalChartResidues_partition v n hn quarticResidueChart1).1] at hmem
      exact hmem
    let y : quarticLocalChart1 v := ⟨x,hx'⟩
    refine ⟨quarticLocalUChartMap v (Sum.inr y),?_,?_⟩
    · change quarticLocalUCode v n (quarticLocalUChartMap v (Sum.inr y))=Sum.inr a.val
      rw [quarticLocalUCode_apply_chart]
      exact congrArg Sum.inr hx
    · simp only [quarticLocalChart1_transform,quarticLocalUFieldMatrix_apply1]
      rfl
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := quarticLocalUChartMap_surjective v u
    change quarticLocalUCode v n (quarticLocalUChartMap v x)=Sum.inr a.val at hu
    rw [quarticLocalUCode_apply_chart] at hu
    cases x with
    | inl x => cases hu
    | inr x =>
      refine ⟨quarticLocalUFieldVector v x.val,⟨x.val,Sum.inr.inj hu,rfl⟩,?_⟩
      simp only [quarticLocalChart1_transform,quarticLocalUFieldMatrix_apply1]

end SelmerRank
