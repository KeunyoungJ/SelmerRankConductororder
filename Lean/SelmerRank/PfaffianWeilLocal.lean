import SelmerRank.PfaffianWeilSelector
import SelmerRank.CubicFiniteAdeles
import SelmerRank.LocalConstrainedPairCoset

/-! Integral compact open subgroups in the actual local level-five
central quotient. The first matrix acts by congruence. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Matrix NumberField Filter Set
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.PfaffianWeilLocal
open PfaffianWeilGroup
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def unit : Subgroup (LocalField v)ˣ where
  carrier := {t | localValuation v (t : LocalField v) = 1}
  one_mem' := map_one (localValuation v)
  mul_mem' := by
    intro s t hs ht
    change localValuation v ((s:LocalField v) * t) = 1
    rw [map_mul,show localValuation v (s:LocalField v) = 1 from hs,
      show localValuation v (t:LocalField v) = 1 from ht,one_mul]
  inv_mem' := by
    intro s hs
    change localValuation v ((s⁻¹:(LocalField v)ˣ):LocalField v) = 1
    rw [Units.val_inv_eq_inv_val,map_inv₀,show localValuation v (s:LocalField v) = 1 from hs,inv_one]

def ordinary (m : ℕ) : Subgroup (GL (Fin m) (LocalField v)) :=
  (GeneralLinearGroup.map (n:=Fin m) (LocalIntegers v).subtype).range

def pair : Subgroup (PairGL (LocalField v)) := (ordinary v 5).prod (ordinary v 5)
def kerU : Subgroup (Kernel (LocalField v)) := (pair v).comap (Kernel (LocalField v)).subtype
def groupU : Subgroup (GroupFive (LocalField v)) := (kerU v).map project

theorem mem_unit (t : (LocalField v)ˣ) : t ∈ unit v ↔ localValuation v (t:LocalField v) = 1 := Iff.rfl

theorem unit_range : Set.range (Units.map (LocalIntegers v).subtype.toMonoidHom) =
    (unit v : Set (LocalField v)ˣ) := by
  ext t
  change (∃ s, Units.map (LocalIntegers v).subtype.toMonoidHom s = t) ↔ t ∈ unit v
  constructor
  · rintro ⟨s,rfl⟩
    exact (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mp s.isUnit
  · intro ht
    let s : LocalIntegers v := ⟨(t:LocalField v),le_of_eq ((mem_unit v t).mp ht)⟩
    have hs : IsUnit s :=
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mpr ht
    exact ⟨hs.unit,Units.ext rfl⟩

theorem unit_open : IsOpen (unit v : Set (LocalField v)ˣ) :=
  (show IsOpen {x : LocalField v | localValuation v x = 1} from valuation_one_isOpen).preimage
    Units.continuous_val

theorem unit_compact : IsCompact (unit v : Set (LocalField v)ˣ) := by
  rw [← unit_range]
  apply isCompact_range
  exact Units.continuous_map continuous_subtype_val

theorem mem_ordinary {m : ℕ} (g : GL (Fin m) (LocalField v)) :
    g ∈ ordinary v m ↔ localGL v g.val := by
  constructor
  · rintro ⟨G,rfl⟩
    exact localGL_of_integral v G.val (Units.isUnit G.det)
  · intro hg
    let G : GL (Fin m) (LocalIntegers v) :=
      GeneralLinearGroup.mk'' (localGL_lift v g.val hg) (localGL_lift_det_unit v g.val hg)
    exact ⟨G,Units.ext rfl⟩

theorem ordinary_compact (m : ℕ) :
    IsCompact (ordinary v m : Set (GL (Fin m) (LocalField v))) := by
  let : CompactSpace (Matrix (Fin m) (Fin m) (LocalIntegers v)) := by
    change CompactSpace (Fin m → Fin m → LocalIntegers v)
    infer_instance
  let : CompactSpace (GL (Fin m) (LocalIntegers v)) := by
    change CompactSpace (Matrix (Fin m) (Fin m) (LocalIntegers v))ˣ
    infer_instance
  have hm : Continuous (GeneralLinearGroup.map (n:=Fin m) (LocalIntegers v).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  exact isCompact_range hm

theorem ordinary_open (m : ℕ) :
    IsOpen (ordinary v m : Set (GL (Fin m) (LocalField v))) := by
  have he : (ordinary v m : Set (GL (Fin m) (LocalField v))) =
      {g | localGL v g.val} := Set.ext (mem_ordinary v)
  rw [he]
  let A : Set (LocalField v) := LocalIntegers v
  let B : Set (LocalField v) := {x | localValuation v x=1}
  have hA : IsOpen A := Valued.isOpen_valuationSubring (LocalField v)
  have hB : IsOpen B := valuation_one_isOpen
  have hc : Continuous (fun g : GL (Fin m) (LocalField v) => g.val) := Units.continuous_val
  have hentry (i j : Fin m) : IsOpen {g : GL (Fin m) (LocalField v) | g.val i j ∈ A} :=
    hA.preimage ((continuous_apply j).comp ((continuous_apply i).comp hc))
  have hh : IsOpen {g : GL (Fin m) (LocalField v) | ∀ i j, g.val i j ∈ A} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hentry i))
  exact hh.inter (hB.preimage hc.matrix_det)

theorem pair_compact : IsCompact (pair v : Set (PairGL (LocalField v))) :=
  (ordinary_compact v 5).prod (ordinary_compact v 5)

theorem pair_open : IsOpen (pair v : Set (PairGL (LocalField v))) :=
  (ordinary_open v 5).prod (ordinary_open v 5)

theorem kernel_closed : IsClosed (Kernel (LocalField v) : Set (PairGL (LocalField v))) := by
  have he : (Kernel (LocalField v) : Set (PairGL (LocalField v))) =
      {p | p.1.val.det ^ 2 * p.2.val.det = 1} := by
    ext p
    exact Units.ext_iff
  rw [he]
  have h : Continuous (fun g : GL (Fin 5) (LocalField v) => g.val.det) :=
    Units.continuous_val.matrix_det
  exact isClosed_eq (((h.comp continuous_fst).pow 2).mul (h.comp continuous_snd)) continuous_const

theorem kerU_compact : IsCompact (kerU v : Set (Kernel (LocalField v))) :=
  (kernel_closed v).isClosedEmbedding_subtypeVal.isCompact_preimage (pair_compact v)

theorem kerU_open : IsOpen (kerU v : Set (Kernel (LocalField v))) :=
  (pair_open v).preimage continuous_subtype_val

theorem groupU_compact : IsCompact (groupU v : Set (GroupFive (LocalField v))) :=
  (kerU_compact v).image QuotientGroup.continuous_mk

theorem groupU_open : IsOpen (groupU v : Set (GroupFive (LocalField v))) :=
  QuotientGroup.isOpenMap_coe _ (kerU_open v)

theorem mem_pair (g : PairGL (LocalField v)) :
    g ∈ pair v ↔ localGL v g.1.val ∧ localGL v g.2.val :=
  and_congr (mem_ordinary v g.1) (mem_ordinary v g.2)

theorem character_integral {g : PairGL (LocalField v)} (h : g ∈ pair v) :
    character g ∈ unit v := by
  obtain ⟨h₁,h₂⟩ := (mem_pair v g).mp h
  change localValuation v (g.1.val.det ^ 2 * g.2.val.det) = 1
  rw [map_mul,map_pow,h₁.2,h₂.2,one_pow,one_mul]

theorem split_integral {u : (LocalField v)ˣ} (h : u ∈ unit v) : split u ∈ pair v := by
  refine (mem_pair v _).mpr ⟨localGL_one v,?_⟩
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

theorem scalar_integral {u : (LocalField v)ˣ} (h : u ∈ unit v) :
    GeneralLinearGroup.scalar (Fin 5) u ∈ ordinary v 5 := by
  rw [mem_ordinary]
  change localGL v (Matrix.scalar (Fin 5) (u:LocalField v))
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact localGL_smul_unit v (localGL_one v) _ h

theorem central_integral (t : (LocalField v)ˣ) :
    central t ∈ kerU v ↔ t ∈ unit v := by
  constructor
  · intro h
    have hd : localValuation v (detFirst (central t).val : LocalField v) = 1 :=
      ((mem_pair v _).mp h).1.2
    rw [central_detFirst,Units.val_pow_eq_pow_val,map_pow] at hd
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (5:ℕ) ≠ 0)).mp hd
  · intro h
    exact ⟨scalar_integral v ((unit v).zpow_mem h (1:ℤ)),
      scalar_integral v ((unit v).zpow_mem h (-2:ℤ))⟩

/-- A section preserving the integral subgroup. This construction proves
existence at the level of sets only. -/
theorem section_exists :
    ∃ s : GroupFive (LocalField v) → Kernel (LocalField v),
      (∀ x, project (s x) = x) ∧ ∀ x ∈ groupU v, s x ∈ kerU v := by
  have ha (x : GroupFive (LocalField v)) :
      ∃ h : Kernel (LocalField v), project h = x ∧ (x ∈ groupU v → h ∈ kerU v) := by
    by_cases hx : x ∈ groupU v
    · obtain ⟨h,hh,hp⟩ := hx
      exact ⟨h,hp,fun _ => hh⟩
    · obtain ⟨h,hp⟩ := project_surjective x
      exact ⟨h,hp,fun h => (hx h).elim⟩
  choose s hs hu using ha
  exact ⟨s,hs,hu⟩

theorem center_integral (s : GroupFive (LocalField v) → Kernel (LocalField v))
    (hs : ∀ x, project (s x) = x) (hu : ∀ x ∈ groupU v, s x ∈ kerU v)
    (x : GroupFive (LocalField v)) (t : (LocalField v)ˣ) :
    centerEquiv s hs (x,t) ∈ kerU v ↔ x ∈ groupU v ∧ t ∈ unit v := by
  change s x * central t ∈ kerU v ↔ _
  constructor
  · intro h
    have hx : x ∈ groupU v := ⟨_,h,by rw [map_mul,hs,project_central,mul_one]⟩
    exact ⟨hx,(central_integral v t).mp (((kerU v).mul_mem_cancel_left (hu x hx)).mp h)⟩
  · exact fun e => (kerU v).mul_mem (hu x e.1) ((central_integral v t).mpr e.2)

theorem coordinates_integral (s : GroupFive (LocalField v) → Kernel (LocalField v))
    (hs : ∀ x, project (s x) = x) (hu : ∀ x ∈ groupU v, s x ∈ kerU v)
    (u : (LocalField v)ˣ) (x : GroupFive (LocalField v)) (t : (LocalField v)ˣ) :
    coordinates s hs (u,x,t) ∈ pair v ↔
      u ∈ unit v ∧ x ∈ groupU v ∧ t ∈ unit v := by
  exact (detEquiv_integral v u (centerEquiv s hs (x,t))).trans
    (and_congr_right fun _ => center_integral v s hs hu x t)

theorem rational_ordinary_eventually {m : ℕ} (g : GL (Fin m) K) :
    ∀ᶠ v : FinitePrime K in cofinite,
      GeneralLinearGroup.map (algebraMap K (LocalField v)) g ∈ ordinary v m := by
  have hentries : ∀ᶠ v : FinitePrime K in cofinite,∀ i j,coeffOrder v (g.val i j) = 0 :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => coeffOrder_cofinite (g.val i j)))
  filter_upwards [hentries,coeffOrder_cofinite g.val.det] with v hv hd
  refine (mem_ordinary v _).mpr ⟨?_,?_⟩
  · intro i j
    exact localValuation_algebraMap_le_one v (g.val i j) (by rw [hv])
  · change localValuation v ((algebraMap K (LocalField v)).mapMatrix g.val).det = 1
    rw [← (algebraMap K (LocalField v)).map_det,
      localValuation_algebraMap_exp v g.det_ne_zero,hd,neg_zero,WithZero.exp_zero]

theorem rational_pair_eventually (g : PairGL K) :
    ∀ᶠ v : FinitePrime K in cofinite, matrixPairMap 5 5 (algebraMap K (LocalField v)) g ∈ pair v :=
  (rational_ordinary_eventually g.1).and (rational_ordinary_eventually g.2)

theorem rational_unit_eventually (t : Kˣ) :
    ∀ᶠ v : FinitePrime K in cofinite, Units.map (algebraMap K (LocalField v)).toMonoidHom t ∈ unit v := by
  filter_upwards [coeffOrder_cofinite (t:K)] with v hv
  change localValuation v (algebraMap K (LocalField v) (t:K)) = 1
  rw [localValuation_algebraMap_exp v t.ne_zero,hv,neg_zero,WithZero.exp_zero]

theorem rational_kernel_eventually (h : Kernel K) :
    ∀ᶠ v : FinitePrime K in cofinite, liftKernel (algebraMap K (LocalField v)) h ∈ kerU v :=
  rational_pair_eventually h.val

theorem rational_group_eventually (x : GroupFive K) :
    ∀ᶠ v : FinitePrime K in cofinite, liftGroup (algebraMap K (LocalField v)) x ∈ groupU v := by
  obtain ⟨h,rfl⟩ := project_surjective x
  filter_upwards [rational_kernel_eventually h] with v hv
  exact ⟨_,hv,(matrixCentralQuotientMap_mk 5 5 2 1 (-2) (by decide) (algebraMap K (LocalField v)) h).symm⟩

end SelmerRank.PfaffianWeilLocal
