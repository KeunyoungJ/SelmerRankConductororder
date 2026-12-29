import SelmerRank.MatrixSpanCentralAction
import SelmerRank.QuadricWeilGroup

/-! The left action on the actual quotient is obtained by evaluating the
right matrix transform at an inverse lift in the determinant kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3800
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.WeilPairAction

abbrev Mat (m : ℕ) (F : Type) := Matrix (Fin m) (Fin m) F

structure Chart (F N G : Type) [Field F] [Group N] [Group G] (m n k d : ℕ) where
  pos : 0 < m
  dim : n*k = 2*m
  span : N →* Mat m F
  quad : N →* Mat n F
  ext : ∀ x y, span x = span y → quad x = quad y → x = y
  character : ∀ x, (span x).det * (quad x).det ^ k = 1
  lift : ∀ g h, g.det * h.det ^ k = 1 → ∃ x, span x = g ∧ quad x = h
  project : N →* G
  onto : Function.Surjective project
  center : Fˣ →* N
  kernel : project.ker = center.range
  central_span : ∀ t, span (center t) = (t:F)⁻¹ ^ 2 • (1 : Mat m F)
  central_quad : ∀ t, quad (center t) = (t:F) • (1 : Mat n F)
  transform : (Fin d → F) → Mat m F → Mat n F → (Fin d → F)
  transform_one : ∀ a, transform a 1 1 = a
  transform_mul : ∀ a g g' h h', transform (transform a g h) g' h' = transform a (g*g') (h*h')
  transform_center : ∀ a g h (t : F), t ≠ 0 → transform a (t⁻¹ ^ 2 • g) (t • h) = transform a g h

namespace Chart
variable {F N G : Type} [Field F] [Group N] [Group G] {m n k d : ℕ}
  (C : Chart F N G m n k d)

theorem fiber {x y : N} (h : C.project x = C.project y) :
    ∃ t : Fˣ, x = y * C.center t := by
  have he : y⁻¹*x ∈ C.project.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  rw [C.kernel] at he
  obtain ⟨t,ht⟩ := he
  exact ⟨t,by rw [ht,mul_inv_cancel_left]⟩

theorem project_center (t : Fˣ) : C.project (C.center t) = 1 := by
  rw [←MonoidHom.mem_ker,C.kernel]
  exact ⟨t,rfl⟩

theorem span_center (x : N) (t : Fˣ) :
    C.span (x * C.center t) = (t:F)⁻¹ ^ 2 • C.span x := by
  rw [map_mul,C.central_span,Matrix.mul_smul,mul_one]

theorem quad_center (x : N) (t : Fˣ) :
    C.quad (x * C.center t) = (t:F) • C.quad x := by
  rw [map_mul,C.central_quad,Matrix.mul_smul,mul_one]

def inverseLift (g : G) : N := (C.onto g⁻¹).choose

theorem project_inverseLift (g : G) : C.project (C.inverseLift g) = g⁻¹ :=
  (C.onto g⁻¹).choose_spec

def act (g : G) (a : Fin d → F) : Fin d → F :=
  C.transform a (C.span (C.inverseLift g)) (C.quad (C.inverseLift g))

theorem act_project (x : N) (a : Fin d → F) :
    C.act (C.project x)⁻¹ a = C.transform a (C.span x) (C.quad x) := by
  obtain ⟨t,ht⟩ := C.fiber (x:=C.inverseLift (C.project x)⁻¹) (y:=x)
    (by rw [C.project_inverseLift,inv_inv])
  rw [act,ht,C.span_center,C.quad_center,C.transform_center _ _ _ _ t.ne_zero]

theorem act_one (a : Fin d → F) : C.act 1 a = a := by
  simpa only [map_one,inv_one,C.transform_one] using C.act_project 1 a

theorem act_mul (g h : G) (a : Fin d → F) : C.act (g*h) a = C.act g (C.act h a) := by
  have he := C.act_project (C.inverseLift h * C.inverseLift g) a
  rw [map_mul,map_mul,map_mul,C.project_inverseLift,C.project_inverseLift,
    _root_.mul_inv_rev,inv_inv,inv_inv,← C.transform_mul] at he
  exact he

@[instance_reducible] def action : MulAction G (Fin d → F) where
  smul := C.act
  one_smul := C.act_one
  mul_smul := C.act_mul

end Chart

section Specializations

variable (F : Type) [Field F]

theorem scalar_neg_two {m : ℕ} (t : Fˣ) :
    (GeneralLinearGroup.scalar (Fin m) (t^(-2:ℤ))).val = (t:F)⁻¹ ^ 2 • (1 : Mat m F) := by
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    _root_.zpow_neg,show t^(2:ℤ) = t^2 from zpow_natCast t 2,Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val,inv_pow]

theorem scalar_one {m : ℕ} (t : Fˣ) :
    (GeneralLinearGroup.scalar (Fin m) (t^(1:ℤ))).val = (t:F) • (1 : Mat m F) := by
  rw [zpow_one,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]

open QuadricWeilGroup in
def four : Chart F (Kernel F) (GroupFour F) 2 4 1 20 where
  pos := by decide
  dim := by decide
  span := ⟨⟨fun x => x.val.1.val,rfl⟩,fun _ _ => rfl⟩
  quad := ⟨⟨fun x => x.val.2.val,rfl⟩,fun _ _ => rfl⟩
  ext _ _ hg hh := Subtype.ext (Prod.ext (Units.ext hg) (Units.ext hh))
  character x := by
    have he : x.val.1.val.det ^ 1 * x.val.2.val.det = 1 := congrArg Units.val x.property
    change x.val.1.val.det * x.val.2.val.det ^ 1 = 1
    simpa only [pow_one] using he
  lift g h hd := by
    rw [pow_one] at hd
    obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    refine ⟨⟨(GeneralLinearGroup.mkOfDetNeZero g hg,GeneralLinearGroup.mkOfDetNeZero h hh),?_⟩,
      rfl,rfl⟩
    apply Units.ext
    change g.det ^ 1 * h.det = 1
    rw [pow_one,hd]
  project := project
  onto := project_surjective
  center := central
  kernel := project_ker
  central_span := scalar_neg_two F
  central_quad := scalar_one F
  transform := quadricVectorTransform
  transform_one := quadricVectorTransform_one
  transform_mul := quadricVectorTransform_mul
  transform_center := quadricVectorTransform_central

open PfaffianWeilGroup in
def five [CharZero F] : Chart F (Kernel F) (GroupFive F) 5 5 2 50 where
  pos := by decide
  dim := by decide
  span := ⟨⟨fun x => x.val.2.val,rfl⟩,fun _ _ => rfl⟩
  quad := ⟨⟨fun x => x.val.1.val,rfl⟩,fun _ _ => rfl⟩
  ext _ _ hg hh := Subtype.ext (Prod.ext (Units.ext hh) (Units.ext hg))
  character x := by
    have he : x.val.1.val.det ^ 2 * x.val.2.val.det = 1 := congrArg Units.val x.property
    change x.val.2.val.det * x.val.1.val.det ^ 2 = 1
    rw [mul_comm,he]
  lift g h hd := by
    obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    have hh' : h.det ≠ 0 := (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp hh
    refine ⟨⟨(GeneralLinearGroup.mkOfDetNeZero h hh',GeneralLinearGroup.mkOfDetNeZero g hg),?_⟩,
      rfl,rfl⟩
    apply Units.ext
    change h.det ^ 2 * g.det = 1
    rw [mul_comm,hd]
  project := project
  onto := project_surjective
  center := central
  kernel := project_ker
  central_span := scalar_neg_two F
  central_quad := scalar_one F
  transform := pfaffianVectorTransform
  transform_one := pfaffianVectorTransform_one
  transform_mul := pfaffianVectorTransform_mul
  transform_center := pfaffianVectorTransform_central

end Specializations

end SelmerRank.WeilPairAction
