import SelmerRank.HigherRootGrowth
import SelmerRank.QuarticAdjointIntegralGroup

/-! Quantize the archimedean logarithms of possible roots. With the
finite orders fixed, two roots in the same log box differ by a
global integer in a fixed archimedean box. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def rootLogRadius (K : Type) [Field K] [NumberField K] (B : ℝ) : ℝ :=
  Real.log (4*B*B^Module.finrank ℚ K)

def RootArchLabel (K : Type) [Field K] [NumberField K] (B : ℝ) :=
  InfinitePlace K → ↥(Finset.Icc (-⌈rootLogRadius K B⌉) (⌈rootLogRadius K B⌉ : ℤ))

instance rootArchLabelFintype (B : ℝ) : Fintype (RootArchLabel K B) := by
  unfold RootArchLabel
  infer_instance

theorem root_arch_card (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      (Fintype.card (RootArchLabel K B):ℝ) ≤ C * (B^Module.finrank ℚ K)^s := by
  let n := Module.finrank ℚ K
  let A := 2*Real.log 4 + 3 + 2*(1+(n:ℝ))/s
  have hA : 0 < A := by
    have h : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    unfold A
    positivity
  refine ⟨A^n,pow_pos hA _,fun B hB => ?_⟩
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  have h₁ : 1 ≤ B^s := Real.one_le_rpow hB hs.le
  have h₂ : 0 ≤ rootLogRadius K B := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hB))
  have h₃ : Real.log B ≤ B^s / s := by
    rw [le_div_iff₀ hs]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h₀ s)
    rw [Real.log_rpow h₀,mul_comm] at h
    linarith
  have h₄ : (↑(Finset.Icc (-⌈rootLogRadius K B⌉) (⌈rootLogRadius K B⌉ : ℤ)).card:ℝ) ≤ A*B^s := by
    rw [Int.card_Icc,←Int.cast_natCast,Int.toNat_of_nonneg (by
      have hh := Int.ceil_nonneg h₂
      omega)]
    have hc := Int.ceil_lt_add_one (rootLogRadius K B)
    push_cast
    have hh : rootLogRadius K B = Real.log 4 + (1 + (n:ℝ))*Real.log B := by
      rw [rootLogRadius,Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) h₀.ne',
        Real.log_pow]
      unfold n
      ring
    rw [hh] at hc ⊢
    unfold A
    rw [add_mul (2*Real.log 4+3),div_mul_eq_mul_div]
    have h := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2 * (1+(n:ℝ)) by positivity)
    rw [←mul_div_assoc] at h
    have he := le_mul_of_one_le_right (show 0 ≤ 2*Real.log 4 + 3 by
      have hh := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
      positivity) h₁
    linarith
  have hn : Fintype.card (InfinitePlace K) ≤ n := by
    unfold n
    rw [←InfinitePlace.sum_mult_eq,←Finset.card_univ,Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => InfinitePlace.mult_pos
  unfold RootArchLabel
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,←Real.rpow_natCast_mul h₀.le,
    mul_comm (Module.finrank ℚ K:ℝ) s,Real.rpow_mul_natCast h₀.le,←mul_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ _).trans
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by
    unfold A
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    linarith [show 0 ≤ 2*(1+(n:ℝ))/s by positivity]) h₁) hn


theorem root_arch_label (B : ℝ) (x : K) (hx : x ≠ 0)
    (h : ∀ v : InfinitePlace K, v x ≤ 4*B*B^Module.finrank ℚ K ∧
      v x⁻¹ ≤ 4*B*B^Module.finrank ℚ K) :
    ∃ L : RootArchLabel K B, ∀ v, (L v).val = ⌊Real.log (v x)⌋ := by
  have ht (v : InfinitePlace K) :
      -⌈rootLogRadius K B⌉ ≤ ⌊Real.log (v x)⌋ ∧ ⌊Real.log (v x)⌋ ≤ ⌈rootLogRadius K B⌉ := by
    have hp : 0 < v x := (apply_nonneg _ _).lt_of_ne' (map_ne_zero v |>.mpr hx)
    have hq := Real.log_le_log hp (h v).1
    have hr := Real.log_le_log ((apply_nonneg v _).lt_of_ne'
      ((map_ne_zero v).mpr (inv_ne_zero hx))) (h v).2
    rw [map_inv₀,Real.log_inv] at hr
    exact ⟨Int.le_floor.mpr (by rw [Int.cast_neg]; exact neg_le.mpr (hr.trans (Int.le_ceil (rootLogRadius K B)))),
      (Int.floor_le_floor hq).trans (Int.floor_le_ceil _)⟩
  exact ⟨fun v => ⟨_,Finset.mem_Icc.mpr (ht v)⟩,fun v => rfl⟩

theorem root_quotient_integer {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ v : FinitePrime K, coeffOrder v x = coeffOrder v y)
    (ha : ∀ v : InfinitePlace K, ⌊Real.log (v x)⌋ = ⌊Real.log (v y)⌋) :
    ∃ z : 𝓞 K, z ∈ integralArchBox (Real.exp 1) ∧ (z:K) = x/y := by
  obtain ⟨z,hz⟩ := (integral_iff_finitePrimes_unitBall (x/y)).mpr (fun v => by
    rw [localValuation_algebraMap_exp v (div_ne_zero hx hy),←WithZero.exp_zero,
      WithZero.exp_le_exp,coeffOrder_div v hx hy,h,sub_self]
    simp)
  refine ⟨z,?_,hz⟩
  change ‖mixedEmbedding K (z:K)‖ ≤ Real.exp 1
  change (z:K) = x/y at hz
  rw [hz,mixedEmbedding.norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [mixedEmbedding.normAtPlace_apply,map_div₀]
  have hp : 0 < v x := (apply_nonneg _ _).lt_of_ne' ((map_ne_zero v).mpr hx)
  have hq : 0 < v y := (apply_nonneg _ _).lt_of_ne' ((map_ne_zero v).mpr hy)
  rw [←Real.exp_log (div_pos hp hq),Real.exp_le_exp,Real.log_div hp.ne' hq.ne']
  have hu := Int.lt_floor_add_one (Real.log (v x))
  rw [ha v] at hu
  linarith [Int.floor_le (Real.log (v y))]


def RootPosition (a b : 𝓞 K) (B : ℝ) :=
  {x : K // x ≠ 0 ∧
    (∀ v : FinitePrime K, -coeffOrder v (a:K) ≤ coeffOrder v x ∧ coeffOrder v x ≤ coeffOrder v (b:K)) ∧
    (∀ v : InfinitePlace K, v x ≤ 4*B*B^Module.finrank ℚ K ∧ v x⁻¹ ≤ 4*B*B^Module.finrank ℚ K) ∧
    a ≠ 0 ∧ b ≠ 0}

theorem root_position_code (a b : 𝓞 K) (B : ℝ) :
    ∃ f : RootPosition a b B → (RootOrderLabel a b × RootArchLabel K B) × ↥(integralArchBox (K:=K) (Real.exp 1)),
      Function.Injective f := by
  let T := RootPosition a b B
  let U := RootOrderLabel a b × RootArchLabel K B
  choose g hg using fun x : T => root_arch_label B x.val x.property.1 x.property.2.2.1
  let p (x : T) : U := (fun v => ⟨_,Finset.mem_Icc.mpr (x.property.2.1 v.val)⟩,g x)
  choose r hr using fun y : ↥(Set.range p) => y.property
  let s (x : T) : T := r ⟨p x,x,rfl⟩
  have hs (x : T) : p (s x) = p x := hr _
  have h (x : T) : ∃ z : 𝓞 K, z ∈ integralArchBox (Real.exp 1) ∧ (z:K) = x.val / (s x).val := by
    refine root_quotient_integer x.property.1 (s x).property.1 ?_ ?_
    · intro v
      by_cases hv : v ∈ rootSupport a b
      · exact congrArg (fun l : U => (l.1 ⟨v,hv⟩).val) (hs x).symm
      · simp only [rootSupport,Finset.mem_union,mem_coeffSupport,not_or,not_ne_iff] at hv
        have h₁ := x.property.2.1 v
        have h₂ := (s x).property.2.1 v
        rw [hv.1,hv.2] at h₁ h₂
        omega
    · intro v
      exact (hg x v).symm.trans ((congrArg (fun l : U => (l.2 v).val) (hs x).symm).trans (hg (s x) v))
  choose w hw hw' using h
  refine ⟨fun x => (p x,⟨w x,hw x⟩),fun x y he => ?_⟩
  have hp : p x = p y := congrArg Prod.fst he
  have ht : s x = s y := congrArg r (Subtype.ext hp)
  have hz : w x = w y := congrArg (fun l => l.2.val) he
  apply Subtype.ext
  apply (div_left_inj' (s y).property.1).mp
  rw [←ht,←hw' x,ht,←hw' y,hz]


theorem root_position_card :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ a b : 𝓞 K, a ≠ 0 → b ≠ 0 →
      a ∈ integralArchBox B → b ∈ integralArchBox B →
      Finite (RootPosition a b B) ∧
        (Nat.card (RootPosition a b B):ℝ) ≤ C * (B^Module.finrank ℚ K)^(1/4:ℝ) := by
  obtain ⟨C,hC,hc⟩ := root_order_card (K:=K) (1/12) (by norm_num)
  obtain ⟨D,hD,hd⟩ := root_arch_card (K:=K) (1/12) (by norm_num)
  let T := integralArchBox (K:=K) (Real.exp 1)
  let : Finite T := (integralArchBox_finite _ (by positivity : 0 ≤ Real.exp 1)).to_subtype
  let : Fintype T := Fintype.ofFinite T
  refine ⟨C*D*(Fintype.card T:ℝ),mul_pos (mul_pos hC hD) (by
    have ht : Nonempty T := ⟨⟨0,by change ‖integerArchEmbedding K 0‖ ≤ Real.exp 1; simp; positivity⟩⟩
    exact_mod_cast Fintype.card_pos),fun B hB a b ha hb h₁ h₂ => ?_⟩
  obtain ⟨g,hg⟩ := root_position_code a b B
  let : Finite (RootPosition a b B) := Finite.of_injective g hg
  refine ⟨inferInstance,?_⟩
  have hw := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card (α:= (RootOrderLabel a b × RootArchLabel K B) × T),
    Fintype.card_prod,Fintype.card_prod] at hw
  apply (show (Nat.card (RootPosition a b B):ℝ) ≤ (Fintype.card (RootOrderLabel a b):ℝ) *
    Fintype.card (RootArchLabel K B) * Fintype.card T from by exact_mod_cast hw).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hc B hB a b ha hb h₁ h₂)
    (hd B hB) (Nat.cast_nonneg _) (by have h₀ : 0 < B := zero_lt_one.trans_le hB; positivity))
    (Nat.cast_nonneg _)).trans
  rw [mul_mul_mul_comm,←Real.rpow_add (by have h₀ : 0 < B := zero_lt_one.trans_le hB; positivity),
    show (2:ℝ)*(1/12)+1/12 = 1/4 by norm_num,mul_right_comm]

end SelmerRank.HigherRecord

