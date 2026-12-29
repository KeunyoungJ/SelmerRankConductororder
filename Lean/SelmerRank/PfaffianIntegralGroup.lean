import SelmerRank.PfaffianWeilLocal

/-! The level-five group over the local integer ring and its finite
quotients. On fields these definitions agree with the existing matrix
group. The determinant split acts on the second factor, while the
central scalar acts by exponent one on the first factor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.PfaffianIntegralGroup

variable {R S : Type} [CommRing R] [CommRing S]

abbrev PairGL (R : Type) [CommRing R] := GL (Fin 5) R × GL (Fin 5) R

def character : PairGL R →* Rˣ where
  toFun g := (GeneralLinearGroup.det g.1)^2 * GeneralLinearGroup.det g.2
  map_one' := by simp
  map_mul' g h := by simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_pow]; ac_rfl

abbrev Kernel (R : Type) [CommRing R] := (character (R:=R)).ker

def scalars : Rˣ →* PairGL R where
  toFun t := (GeneralLinearGroup.scalar (Fin 5) (t^(1:ℤ)),
    GeneralLinearGroup.scalar (Fin 5) (t^(-2:ℤ)))
  map_one' := by simp
  map_mul' t u := by simp only [mul_zpow,map_mul,Prod.mk_mul_mk]

def central : Rˣ →* Kernel R := scalars.codRestrict _ (fun t => by
  simp only [MonoidHom.mem_ker,character,scalars,MonoidHom.coe_mk,OneHom.coe_mk,
    GeneralLinearGroup.det_scalar,Fintype.card_fin,zpow_one]
  rw [← pow_mul,← zpow_natCast,← zpow_natCast (t ^ (-2 : ℤ)),← _root_.zpow_mul,← _root_.zpow_add]
  norm_num)

instance normal : (central (R:=R)).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨u,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact Prod.ext (GeneralLinearGroup.scalar_commute (u^(1:ℤ)) g.val.1).symm
    (GeneralLinearGroup.scalar_commute (u^(-2:ℤ)) g.val.2).symm

abbrev Quot (R : Type) [CommRing R] := Kernel R ⧸ (central (R:=R)).range
abbrev project : Kernel R →* Quot R := QuotientGroup.mk' central.range

theorem project_surjective : Function.Surjective (project (R:=R)) :=
  QuotientGroup.mk'_surjective _

theorem project_central (u : Rˣ) : project (central u) = 1 :=
  MonoidHom.mem_ker.mp (by rw [project,QuotientGroup.ker_mk']; exact ⟨u,rfl⟩)

theorem project_eq {g h : Kernel R} :
    project g = project h ↔ ∃ t : Rˣ, h = g * central t := by
  constructor
  · intro he
    have hmem : g⁻¹ * h ∈ (central (R:=R)).range := QuotientGroup.leftRel_apply.mp
      (Quotient.exact he)
    obtain ⟨t,ht⟩ := hmem
    exact ⟨t,by rw [ht,mul_inv_cancel_left]⟩
  · rintro ⟨t,rfl⟩
    rw [map_mul,project_central,mul_one]

def mapPair (f : R →+* S) : PairGL R →* PairGL S :=
  (GeneralLinearGroup.map f).prodMap (GeneralLinearGroup.map f)

theorem map_character (f : R →+* S) (g : PairGL R) :
    character (mapPair f g) = Units.map f (character g) := by
  simp [character,mapPair,GeneralLinearGroup.map_det]

def mapKernel (f : R →+* S) : Kernel R →* Kernel S :=
  ((mapPair f).comp (character (R:=R)).ker.subtype).codRestrict _ (fun g => by
    change character (mapPair f g.val) = 1
    rw [map_character,show character g.val = 1 from g.property,map_one])

theorem map_central (f : R →+* S) (u : Rˣ) :
    mapKernel f (central u) = central (Units.map f u) := by
  apply Subtype.ext
  change mapPair f (scalars u) = scalars _
  simp [mapPair,scalars,GeneralLinearGroup.map_scalar]

def reduce (f : R →+* S) : Quot R →* Quot S :=
  QuotientGroup.map _ _ (mapKernel f) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,(map_central f t).symm⟩)

theorem reduce_project (f : R →+* S) (g : Kernel R) :
    reduce f (project g) = project (mapKernel f g) := rfl

def diag (u : Rˣ) : GL (Fin 5) R :=
  GeneralLinearGroup.mk'' (diagonal (fun i => if i = 0 then (u:R) else 1)) (by
    rw [det_diagonal]
    simp)

theorem diag_val (u : Rˣ) :
    (diag u).val = diagonal (fun i => if i = 0 then (u:R) else 1) := rfl

def split : Rˣ →* PairGL R where
  toFun t := (1,diag t)
  map_one' := by
    refine Prod.ext rfl ?_
    change diag (1 : Rˣ) = 1
    apply Units.ext
    simp [diag_val]
  map_mul' t u := by
    refine Prod.ext (one_mul _).symm ?_
    change diag (t*u) = diag t * diag u
    apply Units.ext
    simp only [diag_val,Units.val_mul,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split_ifs <;> simp

theorem character_split (t : Rˣ) : character (split t) = t := by
  change GeneralLinearGroup.det (1 : GL (Fin 5) R) ^ 2 * GeneralLinearGroup.det (diag t) = t
  rw [map_one,one_pow,one_mul]
  apply Units.ext
  change (diag t).val.det = (t:R)
  simp [diag_val]

theorem map_split (f : R →+* S) (u : Rˣ) :
    mapPair f (split u) = split (Units.map f u) := by
  refine Prod.ext (map_one (GeneralLinearGroup.map f)) ?_
  change GeneralLinearGroup.map f (diag u) = diag _
  apply Units.ext
  apply Matrix.ext
  intro i j
  simp [GeneralLinearGroup.map_apply,diag_val,diagonal_apply,apply_ite f]

def correct (g : PairGL R) : Kernel R :=
  ⟨split (character g)⁻¹ * g,by rw [MonoidHom.mem_ker,map_mul,character_split,inv_mul_cancel]⟩

theorem correct_kernel (g : Kernel R) : correct g.val = g := by
  apply Subtype.ext
  change split (character g.val)⁻¹ * g.val = g.val
  rw [show character g.val = 1 from g.property,inv_one,map_one,one_mul]

theorem map_correct (f : R →+* S) (g : PairGL R) :
    mapKernel f (correct g) = correct (mapPair f g) := by
  apply Subtype.ext
  change mapPair f (split (character g)⁻¹ * g) = split (character (mapPair f g))⁻¹ * mapPair f g
  rw [map_mul,map_split,map_character,map_inv]

theorem correct_split (u : Rˣ) (g : PairGL R) : correct (split u * g) = correct g := by
  apply Subtype.ext
  change split (character (split u * g))⁻¹ * (split u * g) = split (character g)⁻¹ * g
  rw [map_mul,character_split,_root_.mul_inv_rev,map_mul,map_inv,map_inv,mul_assoc,inv_mul_cancel_left]

theorem correct_central (g : PairGL R) (t : Rˣ) :
    correct (g * scalars t) = correct g * central t := by
  apply Subtype.ext
  change split (character (g * scalars t))⁻¹ * (g * scalars t) =
    split (character g)⁻¹ * g * scalars t
  rw [map_mul,show character (scalars t) = 1 from (central t).property,mul_one,mul_assoc]

theorem field_eq {F : Type} [Field F] : Quot F = PfaffianWeilGroup.GroupFive F := rfl

def x₀ (g : PairGL R) : R := g.2.val 0 0
def y₀ (g : PairGL R) : R := g.1.val 0 0
def Normalized (g : PairGL R) : Prop := x₀ g = 1 ∧ y₀ g = 1

theorem normalized_one : Normalized (1 : PairGL R) := by
  simp [Normalized,x₀,y₀]

theorem normalized_map (f : R →+* S) {g : PairGL R} (hg : Normalized g) :
    Normalized (mapPair f g) := by
  change f (x₀ g) = 1 ∧ f (y₀ g) = 1
  rw [hg.2,hg.1,map_one]
  exact ⟨rfl,rfl⟩

theorem x_split (t : Rˣ) (g : PairGL R) : x₀ (split t * g) = (t:R) * x₀ g := by
  change ((diag t).val * g.2.val) 0 0 = _
  rw [diag_val,diagonal_mul]
  rfl

theorem y_split (t : Rˣ) (g : PairGL R) : y₀ (split t * g) = y₀ g := by
  change ((1:GL (Fin 5) R)*g.1).val 0 0 = _
  rw [one_mul]
  rfl

theorem x_scalar (t : Rˣ) (g : PairGL R) :
    x₀ (g * scalars t) = x₀ g * ((t^(-2:ℤ) : Rˣ):R) := by
  change (g.2.val * (GeneralLinearGroup.scalar (Fin 5) (t^(-2:ℤ))).val) 0 0 = _
  rw [GeneralLinearGroup.coe_scalar]
  simp [x₀,Matrix.mul_apply,Matrix.scalar_apply,Matrix.diagonal_apply]

theorem y_scalar (t : Rˣ) (g : PairGL R) : y₀ (g * scalars t) = y₀ g * (t:R) := by
  change (g.1.val * (GeneralLinearGroup.scalar (Fin 5) (t^(1:ℤ))).val) 0 0 = _
  rw [zpow_one,GeneralLinearGroup.coe_scalar]
  simp [y₀,Matrix.mul_apply,Matrix.scalar_apply,Matrix.diagonal_apply]

theorem normalized_injective {g h : PairGL R} (hg : Normalized g) (hh : Normalized h)
    (he : project (correct g) = project (correct h)) : g = h := by
  obtain ⟨t,ht⟩ := project_eq.mp he
  have hy := congrArg (fun z : Kernel R => y₀ z.val) ht
  change y₀ (split (character h)⁻¹ * h) =
    y₀ ((split (character g)⁻¹ * g) * scalars t) at hy
  rw [y_split,y_scalar,y_split,hg.2,hh.2,one_mul] at hy
  have ht' : t = 1 := Units.ext hy.symm
  rw [ht',map_one,mul_one] at ht
  have hx := congrArg (fun z : Kernel R => x₀ z.val) ht
  change x₀ (split (character h)⁻¹ * h) = x₀ (split (character g)⁻¹ * g) at hx
  rw [x_split,x_split,hg.1,hh.1,mul_one,mul_one] at hx
  have he' : (character h)⁻¹ = (character g)⁻¹ := Units.ext hx
  have h' : split (character h)⁻¹ * h = split (character g)⁻¹ * g :=
    congrArg Subtype.val ht
  rw [he'] at h'
  exact (mul_left_cancel h').symm

theorem normalize (g : Kernel R) (hx : IsUnit (x₀ g.val)) (hy : IsUnit (y₀ g.val)) :
    ∃ p : PairGL R, Normalized p ∧ project (correct p) = project g := by
  let t := hy.unit⁻¹
  let u := (hx.unit * t^(-2:ℤ))⁻¹
  refine ⟨split u * (g.val * scalars t),⟨?_,?_⟩,?_⟩
  · rw [x_split,x_scalar]
    exact (hx.unit * t^(-2:ℤ)).inv_val
  · rw [y_split,y_scalar]
    exact hy.unit.val_inv
  · rw [correct_split,correct_central,correct_kernel,map_mul,project_central,mul_one]

end SelmerRank.PfaffianIntegralGroup
