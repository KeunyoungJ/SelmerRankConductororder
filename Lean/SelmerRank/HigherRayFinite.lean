import SelmerRank.HigherRayFiber

/-! Finiteness of the signed ray class group. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry CubicRayClass CubicIdealSeries CubicDivisor Filter
variable {K : Type} [Field K] [NumberField K]

variable (R : Finset (FinitePrime K)) (B : IntegralContent K)

theorem signed_finite (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val) :
    Finite (SignedRay R B) := by
  let : Finite (𝓞 K ⧸ B.val) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (nonZeroDivisors.ne_zero B.property)
  choose I hi he using fun i : SignedRay R B => signed_inverse R B hB i
  let g := fun i => ClassGroup.mk0 (I i)
  let u := fun i => (⟨g i, i, rfl⟩ : Set.range g)
  choose k hk using fun j : Set.range g => j.property
  let J := fun i => I (k (u i))
  have hj (i) : Away R (J i) := hi _
  have hcl (i) : ClassGroup.mk0 (J i) = ClassGroup.mk0 (I i) := hk (u i)
  let x := fun i => rayIntegral R (I i) (hi i) / rayIntegral R (J i) (hj i)
  choose b D h₀ hq hp hd hD using fun i => ray_clear_positive R B hB (x i)
  have hlabel (i) : signedLabel R B (D i) = signedLabel R B (I i) / signedLabel R B (J i) := by
    rw [signed_label_eq R B _ (hd i),signed_label_eq R B _ (hi i),signed_label_eq R B _ (hj i),
      ← map_div (QuotientGroup.mk' (rayPrincipal R B)) (rayIntegral R (I i) (hi i))
        (rayIntegral R (J i) (hj i)),←div_eq_one,←map_div (QuotientGroup.mk' (rayPrincipal R B))]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨b i,1,⟨h₀ i,hq i,hp i⟩,⟨one_ne_zero,map_one _,fun v => ?_⟩,?_⟩
    · change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v
      rw [map_one,map_one]
      exact zero_lt_one
    · rw [Ideal.span_singleton_one,FractionalIdeal.coeIdeal_top,one_mul,FractionalIdeal.coeIdeal_span_singleton]
      change _ = (ideal (D i) / (x i).val).val
      rw [div_eq_mul_inv,Units.val_mul,hD i,mul_assoc]
      change _ = _ * ((x i).val * (x i).val⁻¹).val
      rw [mul_inv_cancel,Units.val_one,mul_one]
  have hprincipal (i) : ∃ a : 𝓞 K, Ideal.span {a} = (D i).val := by
    have hk' : ClassGroup.mk K (x i).val = 1 := by
      change ClassGroup.mk K (ideal (I i) / ideal (J i)) = 1
      rw [map_div,ideal,ideal,ClassGroup.mk_mk0,ClassGroup.mk_mk0]
      exact div_eq_one.mpr (hcl i).symm
    have h₁ : ClassGroup.mk K (ideal (D i)) = 1 := by
      let z := Units.mk0 (algebraMap (𝓞 K) K (b i))
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (h₀ i))
      rw [show ideal (D i) = singleton K z * (x i).val from Units.ext (hD i),map_mul,hk',mul_one]
      apply MonoidHom.mem_ker.mp
      rw [← singleton_range]
      exact ⟨z,rfl⟩
    rw [ideal,ClassGroup.mk_mk0] at h₁
    let : (D i).val.IsPrincipal := (ClassGroup.mk0_eq_one_iff (D i).property).mp h₁
    exact ⟨Submodule.IsPrincipal.generator (D i).val,Ideal.span_singleton_generator (D i).val⟩
  choose a ha using hprincipal
  refine Finite.of_injective (fun i => (u i,Ideal.Quotient.mk B.val (a i),raySign (embed (a i)))) ?_
  intro i j hij
  have hu := congrArg Prod.fst hij
  have h' : J i = J j := congrArg (fun t => I (k t)) hu
  have h := signed_principal_pair R B hB (D i) (D j) (hd i) (hd j) _ _ (ha i) (ha j)
    (congrArg (fun t => t.2.1) hij) (congrArg (fun t => t.2.2) hij)
  rw [hlabel,hlabel,h'] at h
  have h'' := (div_left_inj.mp h)
  exact ((mul_eq_one_iff_inv_eq.mp (he i))).symm.trans
    ((congrArg Inv.inv h'').trans (mul_eq_one_iff_inv_eq.mp (he j)))

end SelmerRank.HigherRecord

