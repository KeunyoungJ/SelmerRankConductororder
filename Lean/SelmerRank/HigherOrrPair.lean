import SelmerRank.HigherOrrInput

/-! Subgroups and compact sets in the two-block determinant kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
variable {F : Type} [Field F] {m n k : ℕ}

def blockGroup (C : Subgroup (GL (Fin m) F)) (D : Subgroup (GL (Fin n) F)) :
    Subgroup (Ker F m n k) := (C.prod D).comap (Ker F m n k).subtype

def lowerPair (m n k : ℕ) (F : Type) [Field F] :=
  blockGroup (k:=k) (lowerGroup m F) (lowerGroup n F)

theorem block_group_compact [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (C : Subgroup (GL (Fin m) F)) (D : Subgroup (GL (Fin n) F))
    (hc : IsCompact (C : Set (GL (Fin m) F))) (hd : IsCompact (D : Set (GL (Fin n) F))) :
    IsCompact (blockGroup (k:=k) C D : Set (Ker F m n k)) := by
  have h : IsClosed (Ker F m n k : Set (GL (Fin m) F × GL (Fin n) F)) := by
    have he : (Ker F m n k : Set (GL (Fin m) F × GL (Fin n) F)) =
        {p | p.1.val.det ^ k * p.2.val.det = 1} := by
      ext p
      exact Units.ext_iff
    rw [he]
    exact isClosed_eq (((Units.continuous_val.comp continuous_fst).matrix_det.pow _).mul
      (Units.continuous_val.comp continuous_snd).matrix_det) continuous_const
  exact h.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.prod hd)

theorem lower_pair_commutes (x : Ker F m n k) (hx : x ∈ lowerPair m n k F)
    (h₁ : ∀ i j, (x.val.1⁻¹).val i j = 0 ↔ x.val.1.val j i = 0)
    (h₂ : ∀ i j, (x.val.2⁻¹).val i j = 0 ↔ x.val.2.val j i = 0)
    (s : Fin m → F) (t : Fin n → F) (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (a : GeneralLinearGroup.det (diagonalGL s hs) = 1)
    (b : GeneralLinearGroup.det (diagonalGL t ht) = 1) :
    Commute (make (diagonalGL s hs) (diagonalGL t ht) a b) x :=
  Subtype.ext (Prod.ext (lower_commutes _ hx.1 h₁ s hs) (lower_commutes _ hx.2 h₂ t ht))

theorem pair_lower_unit (x : Fin m → Fin m → F) (y : Fin n → Fin n → F) :
    pair (k:=k) x y ∈ lowerPair m n k F := ⟨lower_unit _,lower_unit _⟩

theorem pair_lower_center {a b : ℤ} (h : (m:ℤ)*k*a+(n:ℤ)*b=0) (t : Fˣ) :
    matrixCentralTorus m n k a b h t ∈ lowerPair m n k F := by
  have h₁ (d : ℕ) (u : Fˣ) : GeneralLinearGroup.scalar (Fin d) u ∈ lowerGroup d F := by
    intro i j h'
    change i < j at h'
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_apply_ne _ h'.ne]
  exact ⟨h₁ _ _,h₁ _ _⟩

end SelmerRank.HigherSiegel
