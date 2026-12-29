import SelmerRank.RepresentationCentralBaseChange
import SelmerRank.PfaffianWeilLocal

/-! Determinant and central coordinates in level four. The first
matrix acts on the pencil and the second acts on the four variables. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.QuadricWeilGroup

variable {F E : Type} [Field F] [Field E]

abbrev PairGL (F : Type) [Field F] := GL (Fin 2) F × GL (Fin 4) F
abbrev character : PairGL F →* Fˣ := matrixDetPair 2 4 1
abbrev Kernel (F : Type) [Field F] := (character (F:=F)).ker
abbrev GroupFour (F : Type) [Field F] := levelFourMatrixGroup (F:=F)
abbrev central : Fˣ →* Kernel F := matrixCentralTorus 2 4 1 (-2) 1 (by decide)
abbrev project : Kernel F →* GroupFour F := QuotientGroup.mk' central.range
abbrev detSecond : PairGL F →* Fˣ := GeneralLinearGroup.det.comp (MonoidHom.snd _ _)

def diag (t : Fˣ) : GL (Fin 2) F :=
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
  toFun t := (diag t,1)
  map_one' := by
    refine Prod.ext ?_ rfl
    change diag (1 : Fˣ) = 1
    apply Units.ext
    simp [diag_val]
  map_mul' t u := by
    refine Prod.ext ?_ (one_mul _).symm
    change diag (t*u) = diag t * diag u
    apply Units.ext
    simp only [diag_val,Units.val_mul,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split_ifs <;> simp

theorem character_split (t : Fˣ) : character (split t) = t := by
  change GeneralLinearGroup.det (diag t) ^ 1 * GeneralLinearGroup.det (1 : GL (Fin 4) F) = t
  rw [map_one,pow_one,mul_one,diag_det]

theorem split_detSecond (t : Fˣ) : detSecond (split t) = 1 := map_one GeneralLinearGroup.det

theorem central_detSecond (t : Fˣ) : detSecond (central t).val = t ^ 4 := by
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 4) (t ^ (1:ℤ))) = t^4
  rw [zpow_one,GeneralLinearGroup.det_scalar,Fintype.card_fin]

theorem central_injective : Function.Injective (central (F:=F)) :=
  matrixCentralTorus_injective 2 4 1 (by decide) (by decide) (-2) 1 (by decide) (Or.inr rfl)

theorem project_surjective : Function.Surjective (project (F:=F)) :=
  QuotientGroup.mk'_surjective _

theorem project_ker : (project (F:=F)).ker = central.range :=
  QuotientGroup.ker_mk' _

theorem project_central (t : Fˣ) : project (central t) = 1 :=
  MonoidHom.mem_ker.mp (by rw [project_ker]; exact ⟨t,rfl⟩)

theorem local_factor [Finite F] :
    (Nat.card (GroupFour F) : ℝ) / (Nat.card F : ℝ)^18 =
      representationGoodFactor (Nat.card F) 4 := by
  change (Nat.card (levelFourMatrixGroup (F:=F)):ℝ) / (Nat.card F:ℝ)^18 =
      specialLinearFactor (Nat.card F) 2 * specialLinearFactor (Nat.card F) 4
  rw [levelFourMatrixGroup_card,Nat.cast_mul,
    ← specialLinearFactor_card (F:=F) 2 (by decide),← specialLinearFactor_card (F:=F) 4 (by decide),
    div_mul_div_comm,←pow_add]
  rfl

def detEquiv (F : Type) [Field F] : Fˣ × Kernel F ≃ PairGL F :=
  Equiv.ofBijective _ (WeilExtension.combine_bijective (Kernel F).subtype character
    (Subgroup.range_subtype _).symm Subtype.val_injective split character_split)

theorem detEquiv_apply (t : Fˣ) (h : Kernel F) :
    detEquiv F (t,h) = split t * h.val := rfl

def centerEquiv (s : GroupFour F → Kernel F) (hs : ∀ x, project (s x) = x) :
    GroupFour F × Fˣ ≃ Kernel F :=
  Equiv.ofBijective _ (WeilExtension.combine_bijective central project project_ker
    central_injective s hs)

def coordinates (s : GroupFour F → Kernel F) (hs : ∀ x, project (s x) = x) :
    Fˣ × (GroupFour F × Fˣ) ≃ PairGL F :=
  ((Equiv.refl _).prodCongr (centerEquiv s hs)).trans (detEquiv F)

theorem coordinates_apply (s : GroupFour F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFour F) (t : Fˣ) :
    coordinates s hs (u,x,t) = split u * (s x * central t).val := rfl

theorem coordinates_character (s : GroupFour F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFour F) (t : Fˣ) : character (coordinates s hs (u,x,t)) = u :=
  WeilExtension.combine_proj (Kernel F).subtype character (Subgroup.range_subtype _).symm
    split character_split (u,s x * central t)

theorem coordinates_detSecond (s : GroupFour F → Kernel F) (hs : ∀ x, project (s x) = x)
    (u : Fˣ) (x : GroupFour F) (t : Fˣ) :
    detSecond (coordinates s hs (u,x,t)) = detSecond (s x).val * t^4 := by
  rw [coordinates_apply,map_mul,split_detSecond,one_mul,Subgroup.coe_mul,map_mul,central_detSecond]

abbrev liftKernel (φ : F →+* E) : Kernel F →* Kernel E := matrixDetKernelMap 2 4 1 φ

abbrev liftGroup (φ : F →+* E) : GroupFour F →* GroupFour E :=
  matrixCentralQuotientMap 2 4 1 (-2) 1 (by decide) φ

theorem split_map (φ : F →+* E) (t : Fˣ) :
    matrixPairMap 2 4 φ (split t) = split (Units.map φ t) := by
  refine Prod.ext ?_ (map_one (GeneralLinearGroup.map φ))
  change GeneralLinearGroup.map φ (diag t) = diag (Units.map φ t)
  apply Units.ext
  ext i j
  simp [GeneralLinearGroup.map_apply,diag_val,diagonal_apply,apply_ite φ]

end SelmerRank.QuadricWeilGroup

open NumberField Filter Set
open scoped NumberField Topology

namespace SelmerRank.QuadricWeilLocal
open QuadricWeilGroup
open PfaffianWeilLocal (ordinary unit ordinary_open ordinary_compact mem_ordinary rational_ordinary_eventually)
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def pair : Subgroup (PairGL (LocalField v)) := (ordinary v 2).prod (ordinary v 4)
def kerU : Subgroup (Kernel (LocalField v)) := (pair v).comap (Kernel (LocalField v)).subtype
def groupU : Subgroup (GroupFour (LocalField v)) := (kerU v).map project

theorem pair_compact : IsCompact (pair v : Set (PairGL (LocalField v))) :=
  (ordinary_compact v 2).prod (ordinary_compact v 4)

theorem pair_open : IsOpen (pair v : Set (PairGL (LocalField v))) :=
  (ordinary_open v 2).prod (ordinary_open v 4)

theorem kernel_closed : IsClosed (Kernel (LocalField v) : Set (PairGL (LocalField v))) := by
  have he : (Kernel (LocalField v) : Set (PairGL (LocalField v))) =
      {p | p.1.val.det ^ 1 * p.2.val.det = 1} := by
    ext p
    exact Units.ext_iff
  rw [he]
  have h (n : ℕ) : Continuous (fun g : GL (Fin n) (LocalField v) => g.val.det) :=
    Units.continuous_val.matrix_det
  exact isClosed_eq ((((h 2).comp continuous_fst).pow 1).mul ((h 4).comp continuous_snd)) continuous_const

theorem kerU_compact : IsCompact (kerU v : Set (Kernel (LocalField v))) :=
  (kernel_closed v).isClosedEmbedding_subtypeVal.isCompact_preimage (pair_compact v)

theorem kerU_open : IsOpen (kerU v : Set (Kernel (LocalField v))) :=
  (pair_open v).preimage continuous_subtype_val

theorem groupU_compact : IsCompact (groupU v : Set (GroupFour (LocalField v))) :=
  (kerU_compact v).image QuotientGroup.continuous_mk

theorem groupU_open : IsOpen (groupU v : Set (GroupFour (LocalField v))) :=
  QuotientGroup.isOpenMap_coe _ (kerU_open v)

theorem mem_pair (g : PairGL (LocalField v)) :
    g ∈ pair v ↔ localGL v g.1.val ∧ localGL v g.2.val :=
  and_congr (mem_ordinary v g.1) (mem_ordinary v g.2)

theorem character_integral {g : PairGL (LocalField v)} (h : g ∈ pair v) :
    character g ∈ unit v := by
  obtain ⟨h₁,h₂⟩ := (mem_pair v g).mp h
  change localValuation v (g.1.val.det ^ 1 * g.2.val.det) = 1
  rw [map_mul,map_pow,h₁.2,h₂.2,one_pow,one_mul]

theorem split_integral {u : (LocalField v)ˣ} (h : u ∈ unit v) : split u ∈ pair v := by
  refine (mem_pair v _).mpr ⟨?_,localGL_one v⟩
  change localGL v (diag u).val
  constructor
  · intro i j
    rw [diag_val,diagonal_apply]
    split_ifs <;> simp [show localValuation v (u:LocalField v) = 1 from h]
  · change localValuation v (GeneralLinearGroup.det (diag u) : LocalField v) = 1
    rw [diag_det]
    exact h

theorem detEquiv_integral (u : (LocalField v)ˣ) (h : Kernel (LocalField v)) :
    detEquiv (LocalField v) (u,h) ∈ pair v ↔ u ∈ unit v ∧ h ∈ kerU v := by
  rw [detEquiv_apply]
  constructor
  · intro he
    have hu := character_integral v he
    rw [map_mul,character_split,show character h.val = 1 from h.property,mul_one] at hu
    exact ⟨hu,(pair v).mul_mem_cancel_left (split_integral v hu) |>.mp he⟩
  · exact fun e => (pair v).mul_mem (split_integral v e.1) e.2

theorem scalar_integral {m : ℕ} {u : (LocalField v)ˣ} (h : u ∈ unit v) :
    GeneralLinearGroup.scalar (Fin m) u ∈ ordinary v m := by
  rw [mem_ordinary]
  change localGL v (Matrix.scalar (Fin m) (u:LocalField v))
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact localGL_smul_unit v (localGL_one v) _ h

theorem central_integral (t : (LocalField v)ˣ) :
    central t ∈ kerU v ↔ t ∈ unit v := by
  constructor
  · intro h
    have hd : localValuation v (detSecond (central t).val : LocalField v) = 1 :=
      ((mem_pair v _).mp h).2.2
    rw [central_detSecond,Units.val_pow_eq_pow_val,map_pow] at hd
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (4:ℕ) ≠ 0)).mp hd
  · intro h
    exact ⟨scalar_integral v ((unit v).zpow_mem h (-2:ℤ)),
      scalar_integral v ((unit v).zpow_mem h (1:ℤ))⟩

/-- A section preserving the integral subgroup. This construction proves
existence at the level of sets only. -/
theorem section_exists :
    ∃ s : GroupFour (LocalField v) → Kernel (LocalField v),
      (∀ x, project (s x) = x) ∧ ∀ x ∈ groupU v, s x ∈ kerU v := by
  have ha (x : GroupFour (LocalField v)) :
      ∃ h : Kernel (LocalField v), project h = x ∧ (x ∈ groupU v → h ∈ kerU v) := by
    by_cases hx : x ∈ groupU v
    · obtain ⟨h,hh,hp⟩ := hx
      exact ⟨h,hp,fun _ => hh⟩
    · obtain ⟨h,hp⟩ := project_surjective x
      exact ⟨h,hp,fun h => (hx h).elim⟩
  choose s hs hu using ha
  exact ⟨s,hs,hu⟩

theorem center_integral (s : GroupFour (LocalField v) → Kernel (LocalField v))
    (hs : ∀ x, project (s x) = x) (hu : ∀ x ∈ groupU v, s x ∈ kerU v)
    (x : GroupFour (LocalField v)) (t : (LocalField v)ˣ) :
    centerEquiv s hs (x,t) ∈ kerU v ↔ x ∈ groupU v ∧ t ∈ unit v := by
  change s x * central t ∈ kerU v ↔ _
  constructor
  · intro h
    have hx : x ∈ groupU v := ⟨_,h,by rw [map_mul,hs,project_central,mul_one]⟩
    exact ⟨hx,(central_integral v t).mp (((kerU v).mul_mem_cancel_left (hu x hx)).mp h)⟩
  · exact fun e => (kerU v).mul_mem (hu x e.1) ((central_integral v t).mpr e.2)

theorem coordinates_integral (s : GroupFour (LocalField v) → Kernel (LocalField v))
    (hs : ∀ x, project (s x) = x) (hu : ∀ x ∈ groupU v, s x ∈ kerU v)
    (u : (LocalField v)ˣ) (x : GroupFour (LocalField v)) (t : (LocalField v)ˣ) :
    coordinates s hs (u,x,t) ∈ pair v ↔
      u ∈ unit v ∧ x ∈ groupU v ∧ t ∈ unit v := by
  exact (detEquiv_integral v u (centerEquiv s hs (x,t))).trans
    (and_congr_right fun _ => center_integral v s hs hu x t)

theorem rational_pair_eventually (g : PairGL K) :
    ∀ᶠ v : FinitePrime K in cofinite, matrixPairMap 2 4 (algebraMap K (LocalField v)) g ∈ pair v :=
  (rational_ordinary_eventually g.1).and (rational_ordinary_eventually g.2)

theorem rational_kernel_eventually (h : Kernel K) :
    ∀ᶠ v : FinitePrime K in cofinite, liftKernel (algebraMap K (LocalField v)) h ∈ kerU v :=
  rational_pair_eventually h.val

theorem rational_group_eventually (x : GroupFour K) :
    ∀ᶠ v : FinitePrime K in cofinite, liftGroup (algebraMap K (LocalField v)) x ∈ groupU v := by
  obtain ⟨h,rfl⟩ := project_surjective x
  filter_upwards [rational_kernel_eventually h] with v hv
  exact ⟨_,hv,(matrixCentralQuotientMap_mk 2 4 1 (-2) 1 (by decide) (algebraMap K (LocalField v)) h).symm⟩

end SelmerRank.QuadricWeilLocal
