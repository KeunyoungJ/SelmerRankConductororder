import SelmerRank.TameResidueField

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {G H R : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup R]

/-- A reduction map sends the norm subgroup to exactly twice the residue
group, and its kernel lies in the norm subgroup. These are the only group
properties needed to identify the norm quotient. -/
def normReductionEquiv (N : H →+ G) (r : G →+ R)
    (hr : Function.Surjective r)
    (himage : N.range.map r = (nsmulAddMonoidHom (α := R) 2).range)
    (hker : r.ker ≤ N.range) :
    G ⧸ N.range ≃+ DivisionQuotient R 2 := by
  let f : G →+ DivisionQuotient R 2 :=
    (QuotientAddGroup.mk' ((nsmulAddMonoidHom (α := R) 2).range)).comp r
  have hf : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective _).comp hr
  have he : f.ker = N.range := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change (QuotientAddGroup.mk' _ (r x) = 0) ↔ x ∈ N.range
    change (↑(r x) : DivisionQuotient R 2) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff,← himage]
    constructor
    · rintro ⟨y,hy,hyx⟩
      have hz : x-y ∈ r.ker := by rw [AddMonoidHom.mem_ker,map_sub,hyx,sub_self]
      exact (sub_add_cancel x y) ▸ N.range.add_mem (hker hz) hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  exact (QuotientAddGroup.congr _ _ (AddEquiv.refl G) (by simpa using he.symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

theorem normReduction_image_eq (N : H →+ G) (r : G →+ R) (s : H →+ R)
    (hs : Function.Surjective s) (hN : ∀ P, r (N P) = 2 • s P) :
    N.range.map r = (nsmulAddMonoidHom (α := R) 2).range := by
  ext x
  constructor
  · rintro ⟨y,⟨P,rfl⟩,hy⟩
    exact ⟨s P,(hN P).symm.trans hy⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨P,rfl⟩ := hs z
    exact ⟨N P,⟨P,rfl⟩,hN P⟩

theorem normReduction_kernel_le (N : H →+ G) (i : G →+ H) (r : G →+ R)
    (hN : ∀ P, N (i P) = 2 • P)
    (hdiv : ∀ P ∈ r.ker, ∃ Q ∈ r.ker, 2 • Q = P) :
    r.ker ≤ N.range := by
  intro P hP
  obtain ⟨Q,_,hQ⟩ := hdiv P hP
  exact ⟨i Q,(hN Q).trans hQ⟩

theorem divisionQuotient_two_card [Finite R] :
    Nat.card (DivisionQuotient R 2) = Nat.card {P : R // P+P = 0} := by
  let f : R →+ R := nsmulAddMonoidHom 2
  have h₁ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h₂ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have he : Nat.card (R ⧸ f.ker) = Nat.card f.range := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [he] at h₂
  have hn : Nat.card f.range ≠ 0 := Nat.card_pos.ne'
  have hh : Nat.card (R ⧸ f.range) = Nat.card f.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn)
    rw [← h₁,mul_comm,← h₂]
  change Nat.card (R ⧸ f.range) = _
  rw [hh]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl R)
  intro x
  change 2 • x = 0 ↔ x+x=0
  rw [two_nsmul]

end SelmerRank
