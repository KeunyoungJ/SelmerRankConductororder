import SelmerRank.QuarticGeneralKummerOrbits

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups BigOperators

namespace SelmerRank

/-- The kernel/image correction can be computed on any subgroup of
finite index on which the endomorphism is injective. -/
theorem range_index_of_injective_subgroup {G : Type} [AddCommGroup G] (f : G →+ G)
    (U : AddSubgroup G) (hu : U.index ≠ 0) (hi : U ⊓ f.ker = ⊥) (hm : U.map f ≤ U) :
    f.range.index = Nat.card f.ker * (U.map f).relIndex U := by
  have hk : Nat.card f.ker * (U ⊔ f.ker).index = U.index := by
    have h := AddSubgroup.relIndex_mul_index (show U ≤ U ⊔ f.ker from le_sup_left)
    rw [AddSubgroup.relIndex_sup_left,← AddSubgroup.inf_relIndex_right U f.ker,
      hi,AddSubgroup.relIndex_bot_left] at h
    exact h
  have h := AddSubgroup.relIndex_mul_index hm
  rw [AddSubgroup.index_map,←hk] at h
  have hn : (U ⊔ f.ker).index ≠ 0 := right_ne_zero_of_mul (hk.trans_ne hu)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [←h]
  ac_rfl

namespace QuarticPoint
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem solubleOrbit_mass [Finite (DivisionQuotient W.toAffine.Point 2)] :
    (∑ᶠ o : SolubleOrbit W,
      (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val)) =
      (Nat.card (DivisionQuotient W.toAffine.Point 2):ℝ)/Nat.card (Torsion W) := by
  let : Finite (SolubleOrbit W) := Finite.of_equiv _ (solubleOrbitEquiv W).symm
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [solubleStabilizer_card W]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    Nat.card_congr (solubleOrbitEquiv W),nsmul_eq_mul]
  ring

theorem solubleOrbit_mass_of_subgroup (U : AddSubgroup W.toAffine.Point)
    (hu : U.index ≠ 0) (hi : U ⊓ (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).ker = ⊥)
    (hd : (U.map (nsmulAddMonoidHom 2)).relIndex U ≠ 0) :
    Finite (DivisionQuotient W.toAffine.Point 2) ∧
    (∑ᶠ o : SolubleOrbit W,
      (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val)) =
      ((U.map (nsmulAddMonoidHom 2)).relIndex U:ℝ) := by
  let f := nsmulAddMonoidHom (α:=W.toAffine.Point) 2
  have hm : U.map f ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact U.nsmul_mem hx 2
  have hc : Nat.card (DivisionQuotient W.toAffine.Point 2) =
      Nat.card (Torsion W) * (U.map f).relIndex U :=
    (AddSubgroup.index_eq_card f.range).symm.trans (range_index_of_injective_subgroup f U hu hi hm)
  let : Finite (Stabilizer W) := (quarticProjectiveStabilizer_bound _ (canonical_nonsingular W)).1
  let : Finite (Torsion W) := Finite.of_equiv _ (equiv W)
  let : Nonempty (Torsion W) := ⟨⟨0,by simp⟩⟩
  have ht : Nat.card (Torsion W) ≠ 0 := Nat.card_pos.ne'
  let hfin : Finite (DivisionQuotient W.toAffine.Point 2) :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (mul_ne_zero ht hd))
  refine ⟨hfin,?_⟩
  rw [solubleOrbit_mass,hc,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht)]

end QuarticPoint
end SelmerRank
