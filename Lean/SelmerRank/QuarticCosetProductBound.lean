import SelmerRank.QuarticSmoothCosetCount
import SelmerRank.RecordSieve

set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped Classical BigOperators NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem seven_pow_primeSet_small_exponent (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ S : Finset (FinitePrime K), (7:ℝ)^S.card≤C*(primeSetNorm S)^ε := by
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) (ε/2) (by positivity)
  refine ⟨C^2,by positivity,fun S => ?_⟩
  calc
    _ ≤ (9:ℝ)^S.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((3:ℝ)^S.card)^2 := by rw [← pow_mul,pow_mul']; norm_num
    _ ≤ (C*(primeSetNorm S)^(ε/2))^2 := pow_le_pow_left₀ (by positivity) (h S) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (primeSetNorm_pos S).le]
      congr 2
      ring

/-- All the valuation at a bad place is retained in the product,
while smooth remaining places contribute only a uniform constant. -/
theorem quarticCosetWeight_product_bound (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (S B : Finset (FinitePrime K)) (ν : FinitePrime K → ℕ)
      (L Z : ℝ), (∏ v ∈ S∩B, primeNorm v^(ν v))≤L → primeSetNorm S≤Z →
      (∏ v ∈ S, if v∈B then primeNorm v^(5*ν v) else (7:ℝ))≤C*L^5*Z^ε := by
  obtain ⟨C,hC,h⟩ := seven_pow_primeSet_small_exponent (K:=K) ε he
  refine ⟨C,hC,?_⟩
  intro S B ν L Z hL hZ
  have h₁ : 0≤L := (Finset.prod_nonneg fun v _=>pow_nonneg (primeNorm_pos v).le _).trans hL
  have h₂ : 0≤Z := (primeSetNorm_pos S).le.trans hZ
  have hp : ∏ v ∈ S, (if v∈B then primeNorm v^(5*ν v) else (7:ℝ)) =
      (∏ v ∈ S∩B, primeNorm v^(ν v))^5 * (7:ℝ)^(S\B).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun v=>v∈B)]
    have he₁ : S.filter (fun v=>v∈B)=S∩B := by ext v; simp
    have he₂ : S.filter (fun v=>v∉B)=S\B := by ext v; simp
    rw [he₁,he₂]
    have hb : ∀ v∈S∩B, v∈B := fun v hv => (Finset.mem_inter.mp hv).2
    have hs : ∀ v∈S\B, v∉B := fun v hv => (Finset.mem_sdiff.mp hv).2
    rw [Finset.prod_congr rfl (fun v hv=>ite_eq_left (hb v hv)),
      Finset.prod_congr rfl (fun v hv=>ite_eq_right (hs v hv)),Finset.prod_const,← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [← pow_mul,Nat.mul_comm]
  rw [hp]
  calc
    _ ≤ L^5*(7:ℝ)^S.card := mul_le_mul (pow_le_pow_left₀ (Finset.prod_nonneg fun v _=>pow_nonneg (primeNorm_pos v).le _) hL 5)
      (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.sdiff_subset)) (by positivity) (by positivity)
    _ ≤ L^5*(C*(primeSetNorm S)^ε) := mul_le_mul_of_nonneg_left (h S) (by positivity)
    _ ≤ L^5*(C*Z^ε) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (primeSetNorm_pos S).le hZ he.le) hC.le) (by positivity)
    _ = _ := by ring

/-- The actual admissible local quartic cosets at recorded bad places
or smooth arrivals at every other place of the support. -/
def quarticCosetsForRecord (f : BinaryQuartic K) (B : Finset (FinitePrime K)) (v : FinitePrime K) :
    Set (LocalQuarticCoset v) :=
  if v∈B then admissibleQuarticCosets v (f.map (algebraMap K (LocalField v)))
  else smoothAdmissibleQuarticCosets v (f.map (algebraMap K (LocalField v)))

def quarticLocalDiscOrder (f : BinaryQuartic K) (v : FinitePrime K)
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) : ℕ :=
  localNatOrder v ((f.map (algebraMap K (LocalField v))).integralLift v hf).discInvariant

theorem quarticCosetsForRecord_card (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (B : Finset (FinitePrime K)) (v : FinitePrime K)
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (htame : v∉B → (6:𝓞 K)∉v.asIdeal) :
    Finite (quarticCosetsForRecord f B v) ∧
    (Nat.card (quarticCosetsForRecord f B v):ℝ) ≤
      if v∈B then primeNorm v^(5*quarticLocalDiscOrder f v hf) else 7 := by
  let g := f.map (algebraMap K (LocalField v))
  have hd' : g.discInvariant≠0 := by
    rw [BinaryQuartic.map_discInvariant]
    exact (map_ne_zero _).mpr hd
  by_cases hv : v∈B
  · rw [quarticCosetsForRecord,ite_eq_left hv,ite_eq_left hv]
    obtain ⟨hfin,hcard⟩ := admissibleQuarticCosets_power_bound v g hf hd'
    refine ⟨hfin,?_⟩
    unfold primeNorm quarticLocalDiscOrder
    exact_mod_cast hcard
  · rw [quarticCosetsForRecord,ite_eq_right hv,ite_eq_right hv]
    obtain ⟨hfin,hcard⟩ := smoothAdmissibleQuarticCosets_count v (htame hv) g hf hd'
    exact ⟨hfin,by exact_mod_cast hcard⟩

/-- The product of actual local coset counts for the specified bad
record is bounded by L^5 Z^ε. This is the local factor of the
fixed-rational-orbit estimate. -/
theorem quarticCosetsForRecord_product_bound (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (f : BinaryQuartic K) (_hd : f.discInvariant≠0)
      (S B : Finset (FinitePrime K))
      (hf : ∀ v, (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
      (_htame : ∀ v∈S\B, (6:𝓞 K)∉v.asIdeal)
      (L Z : ℝ), (∏ v ∈ S∩B, primeNorm v^(quarticLocalDiscOrder f v (hf v)))≤L →
      primeSetNorm S≤Z →
      Finite (∀ v : S, quarticCosetsForRecord f B v.val) ∧
      (Nat.card (∀ v : S, quarticCosetsForRecord f B v.val):ℝ)≤C*L^5*Z^ε := by
  obtain ⟨C,hC,h⟩ := quarticCosetWeight_product_bound (K:=K) ε he
  refine ⟨C,hC,?_⟩
  intro f hd S B hf htame L Z hL hZ
  have hloc (v : S) := quarticCosetsForRecord_card f hd B v.val (hf v.val)
    (fun hb=>htame v.val (Finset.mem_sdiff.mpr ⟨v.property,hb⟩))
  let (v : S) : Finite (quarticCosetsForRecord f B v.val) := (hloc v).1
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_pi,Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun v _=>(hloc v).2)).trans ?_
  change (∏ v ∈ S.attach, if v.val∈B then primeNorm v.val^(5*quarticLocalDiscOrder f v.val (hf v.val)) else (7:ℝ))≤_
  rw [Finset.prod_attach S (fun v=> if v∈B then primeNorm v^(5*quarticLocalDiscOrder f v (hf v)) else (7:ℝ))]
  exact h S B (fun v=>quarticLocalDiscOrder f v (hf v)) L Z hL hZ

end SelmerRank
