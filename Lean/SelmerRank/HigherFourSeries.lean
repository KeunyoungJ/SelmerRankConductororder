import SelmerRank.HigherFourPole

/-! Pole order five for the square of the base zeta function times three quadratic zeta functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Filter Matrix
open scoped NumberField Classical nonZeroDivisors Topology
namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicIdealSeries CubicDeterminant

variable {K : Type} [Field K] [NumberField K]
variable (L₁ L₂ L₃ : Type) [Field L₁] [NumberField L₁] [Algebra K L₁]
  [Field L₂] [NumberField L₂] [Algebra K L₂] [Field L₃] [NumberField L₃] [Algebra K L₃]
variable (R : Finset (FinitePrime K))

def fourZeta (s : ℝ) (S : Finset (FinitePrime K)) : ℝ :=
  (zeta s (S ∪ R))^2 * |Z L₁ R s S| * |Z L₂ R s S| * |Z L₃ R s S|

theorem four_zeta_insert {s : ℝ} (hs : 1 < s) (S : Finset (FinitePrime K))
    (v : FinitePrime K) (hv : v ∉ S) :
    fourZeta L₁ L₂ L₃ R s (insert v S) =
      ((1-x R s v)^2 * |c L₁ R s v| * |c L₂ R s v| * |c L₃ R s v|) * fourZeta L₁ L₂ L₃ R s S := by
  unfold fourZeta
  rw [four_base_insert R hs S v hv,Z_insert L₁ R hs S v hv,Z_insert L₂ R hs S v hv,
    Z_insert L₃ R hs S v hv,mul_pow,abs_mul,abs_mul,abs_mul]
  ring

theorem four_zeta_limit {s : ℝ} (hs : 1 < s) : Tendsto (fourZeta L₁ L₂ L₃ R s) atTop (𝓝 1) := by
  have e := ((((four_base_limit R hs).pow 2).mul (tendsto_Z L₁ R hs).abs).mul
    (tendsto_Z L₂ R hs).abs).mul (tendsto_Z L₃ R hs).abs
  rw [abs_one,one_pow,one_mul,one_mul,one_mul] at e
  exact e

theorem four_zeta_pole :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun s => (s-1)^5 * fourZeta L₁ L₂ L₃ R s ∅) (𝓝[>] 1) (𝓝 r) := by
  obtain ⟨r,hr,h⟩ := zeta_residue R
  obtain ⟨r₁,hr₁,h₁⟩ := residue_Z L₁ R
  obtain ⟨r₂,hr₂,h₂⟩ := residue_Z L₂ R
  obtain ⟨r₃,hr₃,h₃⟩ := residue_Z L₃ R
  refine ⟨r^2 * |r₁| * |r₂| * |r₃|,by positivity,?_⟩
  apply ((((h.pow 2).mul h₁.abs).mul h₂.abs).mul h₃.abs).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  simp only [fourZeta,Finset.empty_union,abs_mul,abs_of_pos (sub_pos.mpr hs)]
  ring


variable [IsGalois K L₁] [IsGalois K L₂] [IsGalois K L₃]
variable {G : Type} [CommGroup G] [Fintype G]

structure QuadraticLabel (L : Type) [Field L] [NumberField L] [Algebra K L]
    (f : IntegralContent K → G) : Prop where
  label : Label R f
  degree : Module.finrank K L = 2
  unramified : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1
  split : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 → f (prime v) = 1

def SplitTriple : Prop :=
  ∀ v, v ∉ R →
    let a := (primesAbove (K:=L₁) v).card
    let b := (primesAbove (K:=L₂) v).card
    let d := (primesAbove (K:=L₃) v).card
    (a = 2 ∧ b = 1 ∧ d = 1) ∨ (b = 2 ∧ a = 1 ∧ d = 1) ∨
      (d = 2 ∧ a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2 ∧ d = 2)

variable {f₁ f₂ f₃ : IntegralContent K → G}

theorem four_series_factor (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (h₁ : QuadraticLabel R L₁ f₁) (h₂' : QuadraticLabel R L₂ f₂) (h₃ : QuadraticLabel R L₃ f₃)
    (ht : SplitTriple L₁ L₂ L₃ R) {s : ℝ} (hs : 1 < s) (v : FinitePrime K) :
    |(denominator (f₁ (prime v)) (x R s v)).det| * |(denominator (f₂ (prime v)) (x R s v)).det| *
      |(denominator (f₃ (prime v)) (x R s v)).det| *
        |(denominator (f₁ (prime v)*f₂ (prime v)*f₃ (prime v)) (x R s v)).det| ≤
          (1-x R s v)^2 * |c L₁ R s v| * |c L₂ R s v| * |c L₃ R s v| := by
  by_cases hv : v ∈ R
  · simp [x,c,hv,order_two_factor hG h₂ _ 0 le_rfl zero_le_one]
  refine four_factor hG h₂ _ _ _ _ _ _ _ ?_ ?_ ?_
  · rw [x,ite_eq_right hv]
    exact weight_nonneg s _
  · rw [x,ite_eq_right hv]
    exact (weight_prime_lt_one (zero_lt_one.trans hs) v).le
  obtain ⟨a₁,b₁⟩ := four_extension_factor R L₁ h₁.degree h₁.unramified s v hv
  obtain ⟨a₂,b₂⟩ := four_extension_factor R L₂ h₂'.degree h₂'.unramified s v hv
  obtain ⟨a₃,b₃⟩ := four_extension_factor R L₃ h₃.degree h₃.unramified s v hv
  rcases ht v hv with ⟨a,b,d⟩ | ⟨b,a,d⟩ | ⟨d,a,b⟩ | ⟨a,b,d⟩
  · exact Or.inl ⟨h₁.split v hv a,a₁ a,b₂ b,b₃ d⟩
  · exact Or.inr (Or.inl ⟨h₂'.split v hv b,a₂ b,b₁ a,b₃ d⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₃.split v hv d,a₃ d,b₁ a,b₂ b⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨h₁.split v hv a,h₂'.split v hv b,h₃.split v hv d,a₁ a,a₂ b,a₃ d⟩))


theorem four_series_compare (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (h₁ : QuadraticLabel R L₁ f₁) (h₂' : QuadraticLabel R L₂ f₂) (h₃ : QuadraticLabel R L₃ f₃)
    (h₄ : Label R (f₁*f₂*f₃)) (ht : SplitTriple L₁ L₂ L₃ R) {s : ℝ} (hs : 1 < s) :
    fourZeta L₁ L₂ L₃ R s ∅ ≤ fourDet R f₁ f₂ f₃ s ∅ := by
  apply four_euler_bound _ _ _ _ (fun S => by unfold fourDet; positivity)
    (fun S => by unfold fourZeta; positivity)
    (four_det_insert R h₁.label h₂'.label h₃.label h₄ hs)
    (four_zeta_insert L₁ L₂ L₃ R hs)
    (four_series_factor L₁ L₂ L₃ R hG h₂ h₁ h₂' h₃ ht hs) (fun v => by positivity)
    (four_det_limit R h₁.label h₂'.label h₃.label h₄ hs) (four_zeta_limit L₁ L₂ L₃ R hs)

theorem four_label_contradiction (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (h₁ : QuadraticLabel R L₁ f₁) (h₂' : QuadraticLabel R L₂ f₂) (h₃ : QuadraticLabel R L₃ f₃)
    (h₄ : Label R (f₁*f₂*f₃)) (ht : SplitTriple L₁ L₂ L₃ R) : False := by
  obtain ⟨C,hC⟩ := four_det_pole R h₁.label h₂'.label h₃.label h₄
  obtain ⟨r,hr,hr'⟩ := four_zeta_pole L₁ L₂ L₃ R
  apply four_pole_contradiction _ _ C r hr hr' hC
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact four_series_compare L₁ L₂ L₃ R hG h₂ h₁ h₂' h₃ h₄ ht hs

end SelmerRank.HigherRecord.QuadraticEuler
