import SelmerRank.DiscriminantBadIdealSieve

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

/-- The point part of the large-square-divisor estimate, on the
manuscript's number-field box. The cutoff conditions are precisely
those available from the representation sieve parameters. -/
theorem largeBadIdealBox_height_bound (hn : 0<n) (he : 0<e)
    (b ρ : ℝ) (hb : 0<b) (hb' : b<1/(3*e)) (hρ : 0<ρ)
    (hρ' : (n+1:ℝ)*ρ<b/(8*e)) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Z≥Z₀,
      ((D.largeBadIdealBox (K:=K) (Z^((1/(e:ℝ)+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤
        C*Z^((n+1:ℝ)/e-b/(8*e)) := by
  let r := Module.finrank ℚ K
  let γ : ℝ := (1/(e:ℝ)+ρ)/r
  let τ : ℝ := 1/(4*e)
  let ξ : ℝ := b/(8*e)
  have hr : 0<(r:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have he' : 0<(e:ℝ) := by exact_mod_cast he
  have he₁ : 1≤(e:ℝ) := by exact_mod_cast he
  have hγ : 0<γ := by dsimp [γ]; positivity
  let δ := b/γ
  have hδ : 0<δ := div_pos hb hγ
  obtain ⟨C,hC,hcount⟩ := D.largeBadIdealBox_bound (K:=K) hn he δ hδ
  let E : ℝ := 1+∑ v∈D.exceptionalPlaces K,primeNorm v
  have hE : 1≤E := le_add_of_nonneg_right (Finset.sum_nonneg fun v _=>(primeNorm_pos v).le)
  let Z₀ := max 2 (max ((2:ℝ)^(1/γ)) (E^(1/b)))
  refine ⟨3*C,Z₀,by positivity,le_max_left _ _,?_⟩
  intro Z hZ
  have hZ₂ : 2≤Z := (le_max_left _ _).trans hZ
  have hZ₁ : 1≤Z := by linarith
  have hZ₀ : 0<Z := by linarith
  let B := Z^γ
  let L := Z^b
  have hB : 2≤B := by
    have hh : (2:ℝ)^(1/γ)≤Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
    have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hh hγ.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),show (1/γ)*γ=1 by field_simp,Real.rpow_one] at hh'
  have hL : B^δ≤L := by
    dsimp [B,L,δ]
    rw [← Real.rpow_mul hZ₀.le,show γ*(b/γ)=b by field_simp]
  have hγr : γ*(r:ℝ)=1/(e:ℝ)+ρ := by dsimp [γ]; field_simp
  have hBL : L^2≤B^r := by
    dsimp [B,L]
    rw [← Real.rpow_mul_natCast hZ₀.le,← Real.rpow_mul_natCast hZ₀.le,hγr]
    apply Real.rpow_le_rpow_of_exponent_le hZ₁
    push_cast
    have hh : b*3<1/(e:ℝ) := by
      have hh := (lt_div_iff₀ (by positivity : 0<3*(e:ℝ))).mp hb'
      apply (lt_div_iff₀ he').mpr
      nlinarith
    linarith
  have hEL : ∀ v∈D.exceptionalPlaces K,primeNorm v≤L := by
    intro v hv
    have hh : E^(1/b)≤Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
    have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hE) _) hh hb.le
    rw [← Real.rpow_mul (zero_le_one.trans hE),show (1/b)*b=1 by field_simp,Real.rpow_one] at hh'
    have hs : primeNorm v≤∑ w∈D.exceptionalPlaces K,primeNorm w :=
      Finset.single_le_sum (fun w _=>(primeNorm_pos w).le) hv
    exact (hs.trans (le_add_of_nonneg_left zero_le_one)).trans hh'
  have h := hcount B L hB hL hBL hEL
  have hBpow (d : ℕ) : B^(r*d)=Z^((1/(e:ℝ)+ρ)*d) := by
    dsimp [B]
    rw [← Real.rpow_mul_natCast hZ₀.le,Nat.cast_mul,← mul_assoc,hγr]
  let a := (n+1:ℝ)/e
  let U := Z^(a-ξ)
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  have hρξ : (n+1:ℝ)*ρ<ξ := hρ'
  have hτb : b*τ=2*ξ := by dsimp [τ,ξ]; ring
  have hτ : τ≤1 := by dsimp [τ]; apply (div_le_iff₀ (by positivity : 0<4*(e:ℝ))).mpr; linarith
  have hξ' : 2*ξ≤1/(e:ℝ) := by
    rw [← hτb]
    have hh : b≤1/(e:ℝ) := by
      refine hb'.le.trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) he' (by linarith)
    exact (mul_le_mul_of_nonneg_left hτ hb.le).trans (by simpa using hh)
  have h₁ : B^(r*(n+1))/L≤U := by
    rw [hBpow]
    change Z^((1/(e:ℝ)+ρ)*(↑(n+1):ℝ))/Z^b≤_
    rw [← Real.rpow_sub hZ₀]
    apply Real.rpow_le_rpow_of_exponent_le hZ₁
    push_cast
    dsimp [a]
    have hh : b*τ≤b := by simpa using mul_le_mul_of_nonneg_left hτ hb.le
    simp only [div_eq_mul_inv,one_mul]
    nlinarith only [hρξ,hτb,hh]
  have h₂ : B^(r*n)≤U := by
    rw [hBpow]
    apply Real.rpow_le_rpow_of_exponent_le hZ₁
    dsimp [a]
    simp only [div_eq_mul_inv,one_mul] at hξ' ⊢
    nlinarith only [hρξ,hξ',hρ]
  have h₃ : B^(r*(n+1))/L^τ≤U := by
    rw [hBpow]
    dsimp only [L]
    rw [← Real.rpow_mul hZ₀.le,← Real.rpow_sub hZ₀]
    apply Real.rpow_le_rpow_of_exponent_le hZ₁
    push_cast
    dsimp [a]
    simp only [div_eq_mul_inv,one_mul]
    nlinarith only [hρξ,hτb]
  change ((D.largeBadIdealBox (K:=K) B L).ncard:ℝ)≤3*C*U
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hC.le) ?_)
  ring_nf
  exact le_rfl

end SelmerRank.HomogeneousDiscriminant
