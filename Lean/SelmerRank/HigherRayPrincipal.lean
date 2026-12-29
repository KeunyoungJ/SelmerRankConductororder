import SelmerRank.HigherRayIdeal

/-! Signed principal ideals and their integral generators. -/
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

def rayPositive (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ Ideal.Quotient.mk B.val a = 1 ∧ ∀ v, 0 < (embed a).1 v

theorem ray_positive_mul {a b : 𝓞 K} (ha : rayPositive B a) (hb : rayPositive B b) :
    rayPositive B (a*b) :=
  ⟨mul_ne_zero ha.1 hb.1,by rw [map_mul,ha.2.1,hb.2.1,one_mul],fun v => by
    change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K (a*b))).1 v
    rw [map_mul,map_mul]
    exact mul_pos (ha.2.2 v) (hb.2.2 v)⟩

def rayPrincipal : Subgroup (rayIdeals R) where
  carrier := {x | ∃ a b, rayPositive B a ∧ rayPositive B b ∧
    (Ideal.span {a} : NFFractionalIdeal K) = (Ideal.span {b} : NFFractionalIdeal K) * x.val.val}
  one_mem' := by
    have h : rayPositive B 1 := ⟨one_ne_zero,map_one _,fun v => by
      change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v
      rw [map_one,map_one]
      exact zero_lt_one⟩
    exact ⟨1,1,h,h,(mul_one _).symm⟩
  mul_mem' := by
    rintro x y ⟨a,b,ha,hb,h⟩ ⟨c,d,hc,hd,h'⟩
    refine ⟨a*c,b*d,ray_positive_mul B ha hc,ray_positive_mul B hb hd,?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_mul,h,h']
    change _ = _ * (x.val.val*y.val.val)
    ac_rfl
  inv_mem' := by
    rintro x ⟨a,b,ha,hb,h⟩
    refine ⟨b,a,hb,ha,?_⟩
    rw [h,mul_assoc]
    change _ = _ * (x.val*x.val⁻¹).val
    rw [mul_inv_cancel,Units.val_one,mul_one]

def rayIntegral (I : IntegralContent K) (h : Away R I) : rayIdeals R :=
  ⟨ideal I,(ray_ideal_mem R I).mpr h⟩

theorem ray_principal_iff (I : IntegralContent K) (h : Away R I) :
    rayIntegral R I h ∈ rayPrincipal R B ↔ ∃ a, rayPositive B a ∧ Ideal.span {a} = I.val := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have h₁ : Ideal.span {a} = Ideal.span {b} * I.val :=
      FractionalIdeal.coeIdeal_injective (K:=K) (by change (Ideal.span {a} : NFFractionalIdeal K) = ((Ideal.span {b} * I.val:Ideal (𝓞 K)) : NFFractionalIdeal K); rw [FractionalIdeal.coeIdeal_mul]; exact he)
    have h₂ : a ∈ Ideal.span {b} :=
      (Ideal.mul_le_left (I:=Ideal.span {b}) (J:=I.val)) (h₁ ▸ Ideal.subset_span (by simp : a ∈ ({a}:Set (𝓞 K))))
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp h₂
    refine ⟨c,⟨(mul_ne_zero_iff.mp ha.1).2,?_,fun v => ?_⟩,?_⟩
    · simpa [map_mul,hb.2.1] using ha.2.1
    · apply pos_of_mul_pos_right _ (hb.2.2 v).le
      have hp := ha.2.2 v
      change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K (b*c))).1 v at hp
      rw [map_mul,map_mul] at hp
      exact hp
    · rw [← Ideal.span_singleton_mul_span_singleton] at h₁
      exact mul_left_cancel₀ (mt Ideal.span_singleton_eq_bot.mp hb.1) h₁
  · rintro ⟨a,ha,h₁⟩
    refine ⟨a,1,ha,⟨one_ne_zero,map_one _,fun v => ?_⟩,?_⟩
    · change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v
      rw [map_one,map_one]
      exact zero_lt_one
    · rw [h₁,Ideal.span_singleton_one,FractionalIdeal.coeIdeal_top,one_mul]
      rfl

end SelmerRank.HigherRecord

