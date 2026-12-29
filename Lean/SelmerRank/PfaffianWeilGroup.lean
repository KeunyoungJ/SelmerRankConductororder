import SelmerRank.RepresentationCentralBaseChange

/-! Determinant and scalar coordinates on the actual level-five group.
The first matrix acts by congruence and the second acts on the variables. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.PfaffianWeilGroup

variable {F E : Type} [Field F] [Field E]

abbrev PairGL (F : Type) [Field F] := GL (Fin 5) F × GL (Fin 5) F
abbrev character : PairGL F →* Fˣ := matrixDetPair 5 5 2
abbrev Kernel (F : Type) [Field F] := (character (F:=F)).ker
abbrev GroupFive (F : Type) [Field F] := levelFiveMatrixGroup (F:=F)
abbrev central : Fˣ →* Kernel F := matrixCentralTorus 5 5 2 1 (-2) (by decide)
abbrev project : Kernel F →* GroupFive F := QuotientGroup.mk' central.range
abbrev detFirst : PairGL F →* Fˣ :=
  GeneralLinearGroup.det.comp (MonoidHom.fst _ _)

def diag (t : Fˣ) : GL (Fin 5) F :=
  GeneralLinearGroup.mk'' (diagonal (fun j => if j = 0 then (t:F) else 1)) (by
    rw [det_diagonal]
    simp)

theorem diag_val (t : Fˣ) : (diag t).val = diagonal (fun j => if j = 0 then (t:F) else 1) := rfl

theorem diag_det (t : Fˣ) : GeneralLinearGroup.det (diag t) = t := by
  apply Units.ext
  change (diag t).val.det = (t:F)
  rw [diag_val]
  simp

def split : Fˣ →* PairGL F where
  toFun t := (1,diag t)
  map_one' := by
    apply Prod.ext
    · rfl
    · change diag (1 : Fˣ) = 1
      apply Units.ext
      simp [diag_val]
  map_mul' t u := by
    apply Prod.ext
    · exact (one_mul _).symm
    · change diag (t*u) = diag t * diag u
      apply Units.ext
      simp only [diag_val,Units.val_mul,diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      split_ifs <;> simp

theorem character_split (t : Fˣ) : character (split t) = t := by
  change GeneralLinearGroup.det (1 : GL (Fin 5) F) ^ 2 * GeneralLinearGroup.det (diag t) = t
  rw [map_one,one_pow,one_mul,diag_det]

theorem split_detFirst (t : Fˣ) : detFirst (split t) = 1 := map_one GeneralLinearGroup.det

theorem central_detFirst (t : Fˣ) : detFirst (central t).val = t ^ 5 := by
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 5) (t ^ (1:ℤ))) = t^5
  rw [zpow_one,GeneralLinearGroup.det_scalar,Fintype.card_fin]

theorem central_injective : Function.Injective (central (F:=F)) :=
  matrixCentralTorus_injective 5 5 2 (by decide) (by decide) 1 (-2) (by decide) (Or.inl rfl)

theorem project_surjective : Function.Surjective (project (F:=F)) :=
  QuotientGroup.mk'_surjective _

theorem project_ker : (project (F:=F)).ker = central.range :=
  QuotientGroup.ker_mk' _

theorem project_central (t : Fˣ) : project (central t) = 1 :=
  MonoidHom.mem_ker.mp (by rw [project_ker]; exact ⟨t,rfl⟩)

theorem local_factor [Finite F] :
    (Nat.card (GroupFive F) : ℝ) / (Nat.card F : ℝ)^48 =
      representationGoodFactor (Nat.card F) 5 := by
  change (Nat.card (levelFiveMatrixGroup (F:=F)):ℝ) / (Nat.card F:ℝ)^48 =
      specialLinearFactor (Nat.card F) 5 ^ 2
  rw [levelFiveMatrixGroup_card, Nat.cast_pow,
    ← specialLinearFactor_card (F:=F) 5 (by decide),div_pow,← pow_mul]
  rfl


/-- The determinant constraint is split by a diagonal in the second factor. -/
def detEquiv (F : Type) [Field F] : Fˣ × Kernel F ≃ PairGL F where
  toFun p := split p.1 * p.2.val
  invFun g := (character g, ⟨(split (character g))⁻¹ * g,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,character_split,inv_mul_cancel]⟩)
  left_inv p := by
    have h : character (split p.1 * p.2.val) = p.1 := by
      rw [map_mul,character_split,show character p.2.val = 1 from p.2.property,mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (split (character (split p.1 * p.2.val)))⁻¹ * (split p.1 * p.2.val) = p.2.val
    rw [h,inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _

theorem detEquiv_apply (t : Fˣ) (h : Kernel F) :
    detEquiv F (t,h) = split t * h.val := rfl

theorem detEquiv_detFirst (t : Fˣ) (h : Kernel F) :
    detFirst (detEquiv F (t,h)) = detFirst h.val := by
  rw [detEquiv_apply,map_mul,split_detFirst,one_mul]


/-- An arbitrary section of the scalar quotient gives unique coordinates.
The section can later be chosen separately on each measurable chart. -/
theorem center_bijective (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x) :
    Function.Bijective (fun p : GroupFive F × Fˣ => s p.1 * central p.2) := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,u⟩ he
    change s x * central t = s y * central u at he
    have h := congrArg project he
    rw [map_mul,map_mul,project_central,project_central,mul_one,mul_one,hs,hs] at h
    subst y
    exact Prod.ext rfl (central_injective (mul_left_cancel he))
  · intro h
    have hm : (s (project h))⁻¹ * h ∈ central.range := by
      apply (project_ker (F:=F)).le
      rw [MonoidHom.mem_ker,map_mul,map_inv,hs,inv_mul_cancel]
    obtain ⟨t,ht⟩ := hm
    refine ⟨(project h,t),?_⟩
    change s (project h) * central t = h
    rw [ht,mul_inv_cancel_left]

def centerEquiv (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x) :
    GroupFive F × Fˣ ≃ Kernel F := Equiv.ofBijective _ (center_bijective s hs)

def coordinates (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x) :
    Fˣ × (GroupFive F × Fˣ) ≃ PairGL F :=
  ((Equiv.refl _).prodCongr (centerEquiv s hs)).trans (detEquiv F)

theorem coordinates_apply (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFive F) (t : Fˣ) :
    coordinates s hs (u,x,t) = split u * (s x * central t).val := rfl

theorem coordinates_character (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFive F) (t : Fˣ) :
    character (coordinates s hs (u,x,t)) = u := by
  rw [coordinates_apply,map_mul,character_split,
    show character (s x * central t).val = 1 from (s x * central t).property,mul_one]

theorem coordinates_detFirst (s : GroupFive F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFive F) (t : Fˣ) :
    detFirst (coordinates s hs (u,x,t)) = detFirst (s x).val * t^5 := by
  rw [coordinates_apply,map_mul,split_detFirst,one_mul,Subgroup.coe_mul,map_mul,central_detFirst]

theorem split_map (φ : F →+* E) (t : Fˣ) :
    matrixPairMap 5 5 φ (split t) = split (Units.map φ t) := by
  apply Prod.ext
  · exact map_one (GeneralLinearGroup.map φ)
  · change GeneralLinearGroup.map φ (diag t) = diag (Units.map φ t)
    apply Units.ext
    ext i j
    simp [GeneralLinearGroup.map_apply,diag_val,diagonal_apply,apply_ite φ]

theorem detEquiv_map (φ : F →+* E) (t : Fˣ) (h : Kernel F) :
    matrixPairMap 5 5 φ (detEquiv F (t,h)) =
      detEquiv E (Units.map φ t,matrixDetKernelMap 5 5 2 φ h) := by
  rw [detEquiv_apply,detEquiv_apply,map_mul,split_map,matrixDetKernelMap_apply]

end SelmerRank.PfaffianWeilGroup
