import SelmerRank.HigherWindowCore
import SelmerRank.HigherOrbitAverage
import SelmerRank.DiscriminantHeightSieve

/-! Choose the bad ideal cutoff after the exponent in the local
coset bound is known. Decrease the core width to match that cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

structure BadPowers (d e N k c : ℕ) (b ε s β η : ℝ) : Prop where
  window : WindowPowers d e N k b ε s
  small : b < 1/4
  cutoff : 0 < β
  upper : β ≤ b/2
  saving : β < 1/(3*e)
  band : 5*d*ε ≤ β/16
  orbit : 0 < η
  cost : (c:ℝ)*β + η ≤ b/208

theorem bad_powers (d e N k c : ℕ) (hd : 0 < d) (he : 0 < e) (hN : 0 < N) :
    ∃ b ε s β η, BadPowers d e N k c b ε s β η := by
  obtain ⟨b,ε,s,h⟩ := window_powers d e N k hd he hN
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hb := h.positive
  have hε := h.eps_pos
  have h₁ : 6*b < κ e N/2 := by
    have hA : (3:ℝ) ≤ ((2*k*d+3:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left _ _
    linarith [h.saving,mul_le_mul_of_nonneg_left hA hb.le]
  have h₂ : 6*b < 1/(4*(e:ℝ)) := by
    apply h₁.trans_le
    unfold κ
    field_simp
    linarith
  have h₃ : b < 1/4 := by
    have h₄ := (lt_div_iff₀ (by positivity : 0 < 4*(e:ℝ))).mp h₂
    nlinarith
  let β := b/(1000*((c:ℝ)+1))
  have hβ : 0 < β := by unfold β; positivity
  have hc : (c:ℝ)*β + β = b/1000 := by unfold β; field_simp
  have hβ' : β ≤ b/2 := by linarith [mul_nonneg (Nat.cast_nonneg c) hβ.le]
  let t := min ε (β/(80*d))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ ε := min_le_left _ _
  have hband : 5*d*t ≤ β/16 := by
    have hl := (le_div_iff₀ (by positivity : 0 < 80*(d:ℝ))).mp
      (show t ≤ β/(80*d) from min_le_right _ _)
    linarith
  refine ⟨b,t,s,β,β,⟨⟨hb,h.small,ht,ht'.trans h.eps_small,h.exponent_pos,h.exponent_small,h.saving,
    (mul_le_mul_of_nonneg_left ht' (by positivity)).trans h.box,hband.trans (by linarith),h.projection,h.tail⟩,h₃,hβ,hβ',?_,hband,hβ,by linarith⟩⟩
  apply (lt_div_iff₀ (by positivity : 0 < 3*(e:ℝ))).mpr
  nlinarith [(lt_div_iff₀ (by positivity : 0 < 4*(e:ℝ))).mp h₂,
    mul_le_mul_of_nonneg_right hβ' (show 0 ≤ (e:ℝ) by positivity)]


variable {K : Type} [Field K] [NumberField K] {n e k c : ℕ} {b ε s β η : ℝ}

theorem cleared_box {d : ℕ} (u : 𝓞 K) (R : ℝ) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℝ), 0 ≤ T → ∀ (y : Fin d → K) (z : Fin d → 𝓞 K),
      (∀ i, (z i:K) = (u:K)*y i) → (∀ i, |embedding y i| ≤ R*T) →
      ∀ i, z i ∈ integralArchBox (A*T) := by
  let L := (HigherWeilLattice.coords d K).symm.toContinuousLinearMap
  let a := NumberField.mixedEmbedding K (u:K)
  refine ⟨1 + ‖a‖*‖L‖*R,by positivity,fun T hT y z hz hy i => ?_⟩
  have hl : ‖embedding y‖ ≤ R*T := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    (fun j => by rw [Real.norm_eq_abs]; exact hy j)
  have he : L (embedding y) = fun j => NumberField.mixedEmbedding K (y j) :=
    (HigherWeilLattice.coords d K).symm_apply_apply _
  have h := (norm_le_pi_norm _ i).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hl (norm_nonneg _)))
  rw [he] at h
  change ‖NumberField.mixedEmbedding K (z i:K)‖ ≤ _
  rw [hz,map_mul]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_)
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hT

theorem large_box_bound (D : HomogeneousDiscriminant n e) (hn : 0 < n) (he : 0 < e)
    (hde : 6*(n+1) = 5*e) (h : BadPowers (n+1) e (Module.finrank ℚ K) k c b ε s β η)
    (A : ℝ) (hA : 0 < A) :
    ∃ M Z₀ : ℝ, 0 < M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      let L := D.largeBadIdealBox (K:=K) (A*Z^(boxExponent e (Module.finrank ℚ K) ε)) (Z^β)
      L.Finite ∧ (L.ncard:ℝ) ≤ M*Z^(5/6-β/(8*e)) := by
  let d := (n:ℝ)+1
  let N := (Module.finrank ℚ K:ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hd : 0 < d := by unfold d; positivity
  have hb := h.cutoff
  let ρ := β/(10*d*e)
  let τ := β/(40*d*e*N)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hρ' : d*ρ < β/(8*e) := by
    unfold ρ
    field_simp
    linarith
  have hε : 5*d*ε ≤ β/16 := by simpa [d] using h.band
  have hc : τ + boxExponent e (Module.finrank ℚ K) ε ≤ (1/(e:ℝ)+ρ)/N := by
    unfold τ ρ boxExponent N
    unfold N at hN
    field_simp
    linarith
  obtain ⟨M,Z₀,hM,hZ₀,hL⟩ := D.largeBadIdealBox_height_bound (K:=K) hn he β ρ hb h.saving hρ hρ'
  refine ⟨M,max Z₀ (A^(1/τ)),hM,hZ₀.trans (le_max_left _ _),fun Z hZ => ?_⟩
  have hz : 1 ≤ Z := by linarith [hZ₀.trans ((le_max_left _ _).trans hZ)]
  have hz' := zero_lt_one.trans_le hz
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) ((le_max_right _ _).trans hZ) hτ.le
  rw [←Real.rpow_mul hA.le,one_div,inv_mul_cancel₀ hτ.ne',Real.rpow_one] at ht
  have hh : A*Z^(boxExponent e (Module.finrank ℚ K) ε) ≤ Z^((1/(e:ℝ)+ρ)/N) := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [←Real.rpow_add hz']
    exact Real.rpow_le_rpow_of_exponent_le hz hc
  have hf (T : ℝ) (hT : 0 ≤ T) : (D.largeBadIdealBox (K:=K) T (Z^β)).Finite :=
    (Set.Finite.pi' (fun _ : Fin (n+1) => integralArchBox_finite T hT)).subset fun _ hx => hx.1
  refine ⟨hf _ (by positivity),?_⟩
  have hs : D.largeBadIdealBox (K:=K) (A*Z^(boxExponent e (Module.finrank ℚ K) ε)) (Z^β) ⊆
      D.largeBadIdealBox (K:=K) (Z^((1/(e:ℝ)+ρ)/N)) (Z^β) :=
    fun _ hx => ⟨fun i => (hx.1 i).trans hh,hx.2⟩
  have heq : (n+1:ℝ)/e = 5/6 := by
    have h' : 6*(n+1:ℝ) = 5*e := by exact_mod_cast hde
    field_simp
    linarith
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hs (hf _ (by positivity)))).trans
    (by simpa only [heq] using hL Z ((le_max_left _ _).trans hZ))

end SelmerRank.HigherRecord
