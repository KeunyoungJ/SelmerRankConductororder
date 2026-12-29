import SelmerRank.SelmerExactness

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable (G : Type) [AddCommGroup G]

abbrev killedSubgroup (m : ℕ) : AddSubgroup G := (nsmulAddMonoidHom (α := G) m).ker

theorem finite_division_card [Finite G] (m : ℕ) :
    Nat.card (DivisionQuotient G m) = Nat.card (killedSubgroup G m) := by
  let f := nsmulAddMonoidHom (α := G) m
  have h := AddSubgroup.card_ker_mul_card_range f
  have h' := f.range.index_mul_card
  have hp : 0 < Nat.card f.range := Nat.card_pos
  rw [AddSubgroup.index_eq_card] at h'
  exact Nat.eq_of_mul_eq_mul_right hp (h'.trans h.symm)

/-- Exact version of the finitely generated group quotient bound. -/
theorem division_card [AddGroup.FG G] {m : ℕ} (hm : 0 < m) :
    Nat.card (DivisionQuotient G m) = m ^ Module.finrank ℤ G * Nat.card (killedSubgroup G m) := by
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T := Submodule.torsion ℤ G
  let Q := G ⧸ T
  let f : G →+ Q := T.mkQ.toAddMonoidHom
  have hf : Function.Surjective f := T.mkQ_surjective
  let : Module.Finite ℤ Q := inferInstance
  let : Module.IsTorsionFree ℤ Q := inferInstance
  let : Module.Free ℤ Q := inferInstance
  let : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have hr : Module.finrank ℤ Q = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let R := (nsmulAddMonoidHom (α := G) m).range
  let S := (nsmulAddMonoidHom (α := Q) m).range
  have hle : R ≤ S.comap f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,by simp⟩
  let g := QuotientAddGroup.map R S f hle
  have hg : Function.Surjective g :=
    QuotientAddGroup.map_surjective_of_surjective _ _ _ (QuotientAddGroup.mk_surjective.comp hf) hle
  let j : T →+ G ⧸ R := (QuotientAddGroup.mk' R).comp T.subtype.toAddMonoidHom
  have hj : j.range = g.ker := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      change (QuotientAddGroup.mk' S) (f t.val) = 0
      have hh : f t.val = 0 := (Submodule.Quotient.mk_eq_zero (p := T)).mpr t.property
      simp [hh]
    · induction a using QuotientAddGroup.induction_on with
      | _ x =>
        intro hx
        change (QuotientAddGroup.mk (s := S) (f x)) = 0 at hx
        rw [QuotientAddGroup.eq_zero_iff] at hx
        obtain ⟨y,hy⟩ := hx
        obtain ⟨z,rfl⟩ := hf y
        have ht : x - m • z ∈ T := by
          apply (Submodule.Quotient.mk_eq_zero (p := T)).mp
          change f (x-m • z) = 0
          rw [map_sub,map_nsmul]
          exact sub_eq_zero.mpr hy.symm
        refine ⟨⟨x-m • z,ht⟩,?_⟩
        change (QuotientAddGroup.mk' R) (x-m • z) = QuotientAddGroup.mk' R x
        rw [map_sub, map_nsmul]
        have hz : (QuotientAddGroup.mk' R) (m • z) = 0 := (QuotientAddGroup.eq_zero_iff (m • z)).mpr ⟨z,rfl⟩
        rw [← map_nsmul,hz,sub_zero]
  have hjker : j.ker = (nsmulAddMonoidHom (α := T) m).range := by
    ext t
    change j t = 0 ↔ _
    change (QuotientAddGroup.mk (s := R) t.val) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨x,hx⟩
      have hx' : m • x = t.val := hx
      have hh : m • f x = 0 := by
        rw [← map_nsmul,hx']
        exact (Submodule.Quotient.mk_eq_zero (p := T)).mpr t.property
      have hfx : f x = 0 := by
        exact (smul_eq_zero.mp (show (m:ℤ) • f x = 0 by exact_mod_cast hh)).resolve_left (by exact_mod_cast hm.ne')
      exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero (p := T)).mp hfx⟩,Subtype.ext hx'⟩
    · rintro ⟨x,hx⟩
      exact ⟨x.val,congrArg Subtype.val hx⟩
  have hkerCard : Nat.card g.ker = Nat.card (killedSubgroup T m) := by
    rw [← hj]
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange j).toEquiv
    rw [hjker,finite_division_card] at hq
    exact hq.symm
  have htCard : Nat.card (killedSubgroup T m) = Nat.card (killedSubgroup G m) := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩,
      fun x => ⟨⟨x.val,?_⟩,Subtype.ext x.property⟩,fun _ => rfl,fun _ => rfl⟩
    exact ⟨⟨(m:ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hm.ne')⟩,by
      change (m:ℤ) • x.val = 0
      exact_mod_cast (show m • x.val = 0 from x.property)⟩
  have hcard : Nat.card (DivisionQuotient Q m) = m ^ Module.finrank ℤ G := by
    rw [← AddSubgroup.index_eq_card,AddSubgroup.index_range_nsmul,hr]
  have he := AddSubgroup.card_ker_mul_card_of_surjective hg
  rw [hkerCard,htCard,hcard] at he
  exact he.symm.trans (Nat.mul_comm _ _)

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

theorem selmer_card_rank_sha [AddGroup.FG W.toAffine.Point] {m : ℕ} (hm : 0 < m)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, m • P = Q) :
    Nat.card (SelmerClasses W m) =
      m ^ Module.finrank ℤ W.toAffine.Point * Nat.card (killedSubgroup W.toAffine.Point m) *
        Nat.card (shaTorsion W m) := by
  rw [selmer_card_kummer_sha W m hdiv,division_card _ hm]

end SelmerRank
