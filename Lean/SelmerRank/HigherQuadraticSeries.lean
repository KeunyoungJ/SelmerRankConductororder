import SelmerRank.CubicIdealSeries
import SelmerRank.HigherQuadraticEuler

/-! The quadratic version of the Euler factor comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicIdealSeries
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable {G : Type} [CommGroup G]


section Extension
variable [Algebra K L] [IsGalois K L] (L) (R : Finset (FinitePrime K))

theorem degree_card (hd : Module.finrank K L = 2)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {v : FinitePrime K} (hv : v ∉ R) :
    ∃ d : ℕ, (primesAbove (K:=L) v).card * d = 2 ∧
      ∀ w : FinitePrime L, w ∈ primesAbove v → w.asIdeal.inertiaDeg (𝓞 K) = d := by
  have hsum := (sum_ramification_inertia_primes (K:=L) v).trans hd
  have hne : (primesAbove (K:=L) v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hsum
    exact (by decide : (0:ℕ) ≠ 2) hsum
  obtain ⟨w₀,hw₀⟩ := hne
  let : w₀.asIdeal.LiesOver v.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_primesAbove v w₀).mp hw₀)).symm⟩
  have hd' (w : FinitePrime L) (hw : w ∈ primesAbove v) :
      w.asIdeal.inertiaDeg (𝓞 K) = w₀.asIdeal.inertiaDeg (𝓞 K) := by
    let : w.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_primesAbove v w).mp hw)).symm⟩
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal w.asIdeal w₀.asIdeal (L ≃ₐ[K] L)
  refine ⟨_,?_,hd'⟩
  rw [←hsum,←smul_eq_mul,←Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [he w (by rwa [(mem_primesAbove v w).mp hw]),one_mul,hd' w hw]

theorem local_factor (f : IntegralContent K → G) (hd : Module.finrank K L = 2)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (s : ℝ) (v : FinitePrime K) :
    Factor (f (prime v)) (x R s v) (c L R s v) := by
  by_cases hv : v ∈ R
  · exact Or.inr (by simp [c,x,hv])
  obtain ⟨d,hc,hdeg⟩ := degree_card L R hd he hv
  have hc' : c L R s v = (1-weight s (prime v)^d)^(primesAbove (K:=L) v).card := by
    rw [c,ite_eq_right hv,←Finset.prod_const]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [weight_liesOver L s v w hw,hdeg w hw]
  rw [hc',x,ite_eq_right hv]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp ⟨d,hc.symm⟩ with h | h
  · rw [h,one_mul] at hc
    exact Or.inr (by rw [h,pow_one,hc])
  · rw [h] at hc
    have hd1 : d = 1 := by omega
    exact Or.inl ⟨hsplit v hv h,by rw [h,hd1,pow_one]⟩

end Extension
section Index
variable [Algebra K L] [IsGalois K L] [Fintype G]

/-- The index bound for labels of ideals prime to a finite exceptional set.
Only a power saving for differences of class counts is needed. -/
theorem ideal_index_bound (hd : Module.finrank K L = 2)
    (R : Finset (FinitePrime K)) (f : IntegralContent K → G) (hf1 : f 1 = 1)
    (hf : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I)
    (hg : ∀ g : G, g^2 = 1)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hcount : ∃ a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - classCount R f 1 X| ≤ C*X^a) :
    Fintype.card G ≤ 2 := by
  obtain ⟨a,C,ha,hC,hcount⟩ := hcount
  obtain ⟨B,hpole⟩ := pole_bound R f ha hC hcount
  obtain ⟨r,hr,hres⟩ := residue_Z L R
  exact index_bound (M R f) (Z L R) (fun v => f (prime v)) (x R) (c L R)
    (fun v => hg _) (fun _ hs => x_bounds R hs) (fun s _ => local_factor L R f hd hsplit he s)
    (fun _ hs => M_insert R f hf hs) (fun _ hs => Z_insert L R hs)
    (fun _ hs => tendsto_M R f hf1 hs) (fun _ hs => tendsto_Z L R hs)
    (fun s => classSeries R f s 1) B r hr hres hpole

theorem ideal_index_bound_of_asymptotic (hd : Module.finrank K L = 2)
    (R : Finset (FinitePrime K)) (f : IntegralContent K → G) (hf1 : f 1 = 1)
    (hf : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I)
    (hg : ∀ g : G, g^2 = 1)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hcount : ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - b*X| ≤ C*X^a) :
    Fintype.card G ≤ 2 := by
  apply ideal_index_bound hd R f hf1 hf hg hsplit he
  obtain ⟨b,a,C,ha,hC,hcount⟩ := hcount
  refine ⟨a,C+C,ha,add_nonneg hC hC,?_⟩
  intro X hX i
  rw [add_mul]
  exact (abs_sub_le _ (b*X) _).trans (add_le_add (hcount X hX i)
    (by rw [abs_sub_comm]; exact hcount X hX 1))

end Index
end SelmerRank.HigherRecord.QuadraticEuler

