import SelmerRank.HigherFourLocal

/-! Common-pole control and finite prime removal for ray class labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Filter Matrix
open scoped NumberField Classical nonZeroDivisors Topology
namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicIdealSeries CubicDeterminant
variable {K : Type} [Field K] [NumberField K] {G : Type} [CommGroup G] [Fintype G]

structure Label (R : Finset (FinitePrime K)) (f : IntegralContent K → G) : Prop where
  one : f 1 = 1
  prime_mul : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I
  asymptotic : ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - b*X| ≤ C*X^a

variable (R : Finset (FinitePrime K)) (f : IntegralContent K → G)

theorem four_label_pole (h : Label R f) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), (s-1)*|(M R f s ∅).det| ≤ C := by
  obtain ⟨b,a,C,ha,hC,hcount⟩ := h.asymptotic
  obtain ⟨B,hB⟩ := pole_bound R f ha (add_nonneg hC hC) (fun X hX i => by
    rw [add_mul]
    exact (abs_sub_le _ (b*X) _).trans (add_le_add (hcount X hX i)
      (by rw [abs_sub_comm]; exact hcount X hX 1)))
  refine ⟨Fintype.card (Equiv.Perm G) * (2*B) ^ Fintype.card G,?_⟩
  filter_upwards [hB,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with s h₁ (hs : 1 < s) hs'
  exact det_common_pole _ (sub_pos.mpr hs).le (by linarith) h₁.1 h₁.2


theorem four_label_insert (h : Label R f) {s : ℝ} (hs : 1 < s)
    (S : Finset (FinitePrime K)) (v : FinitePrime K) (hv : v ∉ S) :
    |(M R f s (insert v S)).det| = |(denominator (f (prime v)) (x R s v)).det| * |(M R f s S).det| := by
  have e : M R f s (insert v S) = denominator (f (prime v)) (x R s v) * M R f s S := by
    ext i j
    rw [denominator_mul_apply]
    exact M_insert R f h.prime_mul hs S v hv _ _
  rw [e,det_mul,abs_mul]

theorem four_label_limit (h : Label R f) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S => |(M R f s S).det|) atTop (𝓝 1) := by
  have he : Continuous (fun A : Matrix G G ℝ => A.det) := continuous_id.matrix_det
  simpa only [Function.comp_def,det_one,abs_one] using ((he.tendsto 1).comp
    (tendsto_M R f h.one hs)).abs

theorem four_base_insert {s : ℝ} (hs : 1 < s) (S : Finset (FinitePrime K))
    (v : FinitePrime K) (hv : v ∉ S) :
    zeta s (insert v S ∪ R) = (1-x R s v) * zeta s (S ∪ R) := by
  rw [Finset.insert_union]
  by_cases hr : v ∈ R
  · simp [x,hr,Finset.insert_eq_of_mem (Finset.mem_union_right S hr)]
  rw [x,ite_eq_right hr,zeta_insert hs (by simp [hv,hr])]


theorem four_base_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S => zeta s (S ∪ R)) atTop (𝓝 1) :=
  (tendsto_zeta K hs).comp (tendsto_atTop_mono (fun _ => Finset.subset_union_left)
    tendsto_id)

def fourDet (f₁ f₂ f₃ : IntegralContent K → G) (s : ℝ) (S : Finset (FinitePrime K)) : ℝ :=
  |(M R f₁ s S).det| * |(M R f₂ s S).det| * |(M R f₃ s S).det| * |(M R (f₁*f₂*f₃) s S).det|

theorem four_det_pole {f₁ f₂ f₃ : IntegralContent K → G}
    (h₁ : Label R f₁) (h₂ : Label R f₂) (h₃ : Label R f₃) (h₄ : Label R (f₁*f₂*f₃)) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), (s-1)^4 * fourDet R f₁ f₂ f₃ s ∅ ≤ C := by
  obtain ⟨C₁,h₁⟩ := four_label_pole R _ h₁
  obtain ⟨C₂,h₂⟩ := four_label_pole R _ h₂
  obtain ⟨C₃,h₃⟩ := four_label_pole R _ h₃
  obtain ⟨C₄,h₄⟩ := four_label_pole R _ h₄
  refine ⟨C₁*C₂*C₃*C₄,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,self_mem_nhdsWithin] with s h₁ h₂ h₃ h₄ (hs : 1 < s)
  have hd := (sub_pos.mpr hs).le
  unfold fourDet
  rw [show (s-1)^4 = (s-1)*(s-1)*(s-1)*(s-1) by ring,mul_mul_mul_comm,
    mul_mul_mul_comm ((s-1)*(s-1)) (s-1),mul_mul_mul_comm (s-1) (s-1)]
  exact mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (by positivity)
    ((mul_nonneg hd (abs_nonneg _)).trans h₁)) h₃ (by positivity)
    (mul_nonneg ((mul_nonneg hd (abs_nonneg _)).trans h₁) ((mul_nonneg hd (abs_nonneg _)).trans h₂)))
    h₄ (by positivity) (mul_nonneg (mul_nonneg ((mul_nonneg hd (abs_nonneg _)).trans h₁)
      ((mul_nonneg hd (abs_nonneg _)).trans h₂)) ((mul_nonneg hd (abs_nonneg _)).trans h₃))


theorem four_det_limit {f₁ f₂ f₃ : IntegralContent K → G}
    (h₁ : Label R f₁) (h₂ : Label R f₂) (h₃ : Label R f₃) (h₄ : Label R (f₁*f₂*f₃))
    {s : ℝ} (hs : 1 < s) : Tendsto (fourDet R f₁ f₂ f₃ s) atTop (𝓝 1) := by
  have he := (((four_label_limit R _ h₁ hs).mul (four_label_limit R _ h₂ hs)).mul
    (four_label_limit R _ h₃ hs)).mul (four_label_limit R _ h₄ hs)
  rw [one_mul,one_mul,one_mul] at he
  exact he

theorem four_det_insert {f₁ f₂ f₃ : IntegralContent K → G}
    (h₁ : Label R f₁) (h₂ : Label R f₂) (h₃ : Label R f₃) (h₄ : Label R (f₁*f₂*f₃))
    {s : ℝ} (hs : 1 < s) (S : Finset (FinitePrime K)) (v : FinitePrime K) (hv : v ∉ S) :
    fourDet R f₁ f₂ f₃ s (insert v S) = (|(denominator (f₁ (prime v)) (x R s v)).det| *
      |(denominator (f₂ (prime v)) (x R s v)).det| * |(denominator (f₃ (prime v)) (x R s v)).det| *
      |(denominator (f₁ (prime v)*f₂ (prime v)*f₃ (prime v)) (x R s v)).det|) *
        fourDet R f₁ f₂ f₃ s S := by
  unfold fourDet
  rw [four_label_insert R _ h₁ hs S v hv,four_label_insert R _ h₂ hs S v hv,
    four_label_insert R _ h₃ hs S v hv,four_label_insert R _ h₄ hs S v hv]
  simp only [Pi.mul_apply]
  ring


section Extension

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem four_extension_factor (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hd : Module.finrank K L = 2)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (s : ℝ) (v : FinitePrime K) (hv : v ∉ R) :
    ((primesAbove (K:=L) v).card = 2 → c L R s v = (1-x R s v)^2) ∧
    ((primesAbove (K:=L) v).card = 1 → c L R s v = 1-(x R s v)^2) := by
  obtain ⟨d,hc,hdeg⟩ := degree_card L R hd he hv
  have hc' : c L R s v = (1-weight s (prime v)^d)^(primesAbove (K:=L) v).card := by
    rw [c,ite_eq_right hv,←Finset.prod_const]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [weight_liesOver L s v w hw,hdeg w hw]
  rw [hc',x,ite_eq_right hv]
  constructor
  · intro h
    rw [h] at hc
    rw [h,show d = 1 by omega,pow_one]
  · intro h
    rw [h] at hc
    rw [h,show d = 2 by omega,pow_one]

theorem four_extension_nonneg (L : Type) [Field L] [NumberField L] [Algebra K L] {s : ℝ}
    (hs : 1 < s) (v : FinitePrime K) : 0 ≤ c L R s v := by
  unfold c
  split
  · exact zero_le_one
  · exact Finset.prod_nonneg fun w _ =>
      sub_nonneg.mpr (weight_prime_lt_one (zero_lt_one.trans hs) w).le

end Extension

end SelmerRank.HigherRecord.QuadraticEuler
