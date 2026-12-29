import SelmerRank.CubicWeilFrame
import SelmerRank.CubicUnitRatio

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open Matrix NumberField MulOpposite
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.CubicWeilFinite

open CubicNormIndex

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def principal : Kˣ →* IdealUnit K :=
  Units.map (FractionalIdeal.spanSingleton (𝓞 K)⁰ (P:=K)).toMonoidHom

theorem principal_val (a : Kˣ) :
    (principal a).val = FractionalIdeal.spanSingleton (𝓞 K)⁰ (a:K) := rfl

theorem principal_class (a : Kˣ) : ClassGroup.mk K (principal a) = 1 :=
  ClassGroup.mk_eq_one_iff.mpr ((FractionalIdeal.isPrincipal_iff _).mpr ⟨_,rfl⟩)

theorem principal_one_iff (a : Kˣ) :
    principal a = 1 ↔ ∃ u : (𝓞 K)ˣ, integralUnits K u = a := by
  rw [← MonoidHom.mem_range,integralUnits_range]
  rfl

theorem maps_scalar_iff (A B : Ideals m K) (a : Kˣ) :
    Maps A B (GeneralLinearGroup.scalar (Fin m) a) ↔
      ∀ i, (principal a * B i).val ≤ (A i).val := by
  constructor
  · intro h i
    rw [Units.val_mul,principal_val,FractionalIdeal.spanSingleton_mul_le_iff]
    have hh := h i i
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply_eq] at hh
    exact (mem_div _ _ _).mp hh
  · intro h i j
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
    by_cases he : i=j
    · subst j
      rw [ite_eq_left rfl]
      apply (mem_div _ _ _).mpr
      exact FractionalIdeal.spanSingleton_mul_le_iff.mp (h i)
    · rw [ite_eq_right he]
      exact FractionalIdeal.zero_mem _

theorem arrow_scalar_iff (A B : Ideals m K) (a : Kˣ) :
    Arrow A B (GeneralLinearGroup.scalar (Fin m) a) ↔
      ∀ i, principal a * B i = A i := by
  rw [Arrow,← map_inv,maps_scalar_iff,maps_scalar_iff,map_inv]
  constructor
  · rintro ⟨h,h'⟩ i
    apply Units.ext
    apply le_antisymm (h i)
    have hh := mul_le_mul_right (h' i) (principal a).val
    rwa [← Units.val_mul,← Units.val_mul,mul_inv_cancel_left] at hh
  · intro h
    exact ⟨fun i => le_of_eq (congrArg Units.val (h i)),fun i => by
      rw [← h i,inv_mul_cancel_left]⟩

theorem scalar_dilate_iff [Nonempty (Fin m)] (A : Ideals m K) (c d : Cl K) (a : Kˣ) :
    Arrow (dilate A c) (dilate A d) (GeneralLinearGroup.scalar (Fin m) a) ↔
      c = d ∧ ∃ u : (𝓞 K)ˣ, integralUnits K u = a := by
  rw [arrow_scalar_iff,← principal_one_iff]
  constructor
  · intro h
    let i := Classical.arbitrary (Fin m)
    have he : principal a * rep d = rep c := by
      apply mul_right_cancel (b:=A i)
      rw [mul_assoc]
      exact h i
    have hc := congrArg (ClassGroup.mk K) he
    rw [map_mul,principal_class,one_mul,rep_class,rep_class] at hc
    rw [hc] at he
    exact ⟨hc.symm,mul_right_cancel (he.trans (one_mul _).symm)⟩
  · rintro ⟨rfl,ha⟩ i
    rw [ha,one_mul]

theorem scalar_unit (A : Ideals m K) (u : (𝓞 K)ˣ) :
    Arrow A A (GeneralLinearGroup.scalar (Fin m) (integralUnits K u)) := by
  rw [arrow_scalar_iff,(principal_one_iff _).mpr ⟨u,rfl⟩]
  exact fun _ => one_mul _

theorem lift_unique [Nonempty (Fin m)] {A B : Ideals m K}
    {c d : Cl K} {g g' : GL (Fin m) K}
    (hg : Arrow A (dilate B c) g) (hg' : Arrow A (dilate B d) g')
    (he : ProjGenLinGroup.mk g = ProjGenLinGroup.mk g') :
    c = d ∧ ∃ u : (𝓞 K)ˣ, g * GeneralLinearGroup.scalar (Fin m) (integralUnits K u) = g' := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have h := hg.inv.mul hg'
  rw [← ha,inv_mul_cancel_left] at h
  obtain ⟨hcd,u,rfl⟩ := (scalar_dilate_iff _ _ _ _).mp h
  exact ⟨hcd,u,ha⟩

theorem principal_rep_one (K : Type) [Field K] [NumberField K] :
    ∃ a : Kˣ, principal a = rep 1 := by
  obtain ⟨a,ha⟩ := (FractionalIdeal.isPrincipal_iff (rep (1 : Cl K)).val).mp
    (ClassGroup.mk_eq_one_iff.mp (rep_class _))
  have hn : a ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp (ha ▸ (rep (1 : Cl K)).ne_zero)
  exact ⟨Units.mk0 a hn,Units.ext ha.symm⟩

theorem project_lift_plain {A B : Ideals m K} {s t : Data m K} {γ : GL (Fin m) K}
    (hs : Frame A s) (ht : Frame B t) (h : Projective s t γ) :
    ∃ (d : Cl K) (g : GL (Fin m) K), Arrow A (dilate B d) g ∧
      ProjGenLinGroup.mk g = ProjGenLinGroup.mk γ := by
  obtain ⟨d,a,ha⟩ := project_lift hs ht h 1
  obtain ⟨b,hb⟩ := principal_rep_one K
  have hc : Arrow (dilate A 1) A (GeneralLinearGroup.scalar (Fin m) b) := by
    rw [arrow_scalar_iff,hb]
    exact fun _ => rfl
  exact ⟨d,_,hc.inv.mul ha,by simp [ProjGenLinGroup.mk_scalar]⟩

end SelmerRank.CubicWeilFinite
