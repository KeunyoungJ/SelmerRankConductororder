import SelmerRank.HigherMattuckSurjective
import SelmerRank.QuarticMattuckMass

/-! The finite-index formal subgroup of an elliptic curve over a local field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "w" => ValuationSubring.valuation (LocalIntegers v)
variable (W : WeierstrassCurve (LocalIntegers v)) (m : ℕ)
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))
local notation "c" => w (m:L)
local notation "U" => formalSubgroup A W (c^2)
local notation "t" => reductionParam A W
variable (hm : 0 < (LocalIntegers v).valuation (m:LocalField v))
    (h₁ : (LocalIntegers v).valuation (m:LocalField v) < 1)

include hm h₁ in
theorem formal_log_equivalence (hE : (W.map (A).subtype).IsElliptic) :
    Nonempty (U ≃+ A) := by
  let D := formalLogHom v W m hm h₁
  have hm₀ := (w).pos_iff.mp hm
  let f : U →+ A :=
    { toFun := fun Q => ⟨D Q / (m:L)^2,((A).valuation_le_one_iff _).mp (by
        rw [map_div₀,map_pow,div_le_one₀ (pow_pos hm _)]
        exact (formal_log_value v W m hm h₁ Q).trans_le Q.property.2)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun Q R => Subtype.ext (by simp [add_div]) }
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro Q R h
    apply formal_log_injective v W m hm h₁
    have he : D Q / (m:L)^2 = D R / (m:L)^2 := congrArg Subtype.val h
    exact (div_left_inj' (pow_ne_zero _ hm₀)).mp he
  · intro a
    have ha : w ((a:L)*(m:L)^2) ≤ c^2 := by
      rw [map_mul,map_pow]
      exact mul_le_of_le_one_left zero_le ((A).valuation_le_one a)
    obtain ⟨Q,hQ⟩ := formal_log_surjective v W m hm h₁ hE _ ha
    exact ⟨Q,Subtype.ext (by change D Q/(m:L)^2 = (a:L); rw [show D Q = _ from hQ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hm₀)])⟩

theorem formal_subgroup_of_integral (hE : (W.map (A).subtype).IsElliptic) :
    ∃ T : AddSubgroup P, Finite (P ⧸ T) ∧ Nonempty (T ≃+ A) := by
  obtain ⟨p,hp,hp'⟩ := formal_small_integer v
  refine ⟨formalSubgroup A W (w (p:L)^2),?_,formal_log_equivalence v W p hp hp' hE⟩
  rw [← map_pow]
  exact formal_index_finite v W hE _ (by rw [map_pow]; exact pow_pos hp _)
    (by rw [map_pow]; exact pow_lt_one₀ hp.le hp' (by decide))

theorem mattuck_direct (K : Type) [Field K] [NumberField K] : MattuckInput K := by
  intro v _ _ _ W _
  obtain ⟨C,hC⟩ := WeierstrassCurve.exists_isIntegral (LocalIntegers v) W
  obtain ⟨M,hM⟩ := hC.integral
  have he : C • W = M.map (LocalIntegers v).subtype := hM
  have hE : (M.map (LocalIntegers v).subtype).IsElliptic := he ▸ (inferInstance : (C • W).IsElliptic)
  obtain ⟨T,hT,⟨e⟩⟩ := formal_subgroup_of_integral v M hE
  let f := (Affine.Point.equivOfEq he.symm).trans (Affine.Point.equivVariableChange W C)
  refine ⟨T.map f.toAddMonoidHom,?_,⟨(f.addSubgroupMap T).symm.trans e⟩⟩
  apply Nat.finite_of_card_ne_zero
  rw [←AddSubgroup.index_eq_card]
  exact (AddSubgroup.index_map_equiv T f).trans_ne (by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne')
end SelmerRank.HigherRecord
