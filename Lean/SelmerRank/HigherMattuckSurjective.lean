import SelmerRank.HigherMattuckApprox
import SelmerRank.HigherMattuckCompact

/-! Surjectivity of the formal logarithm by intersection of closed cosets. -/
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

theorem formal_log_shell (hE : (W.map (A).subtype).IsElliptic) (Q : P)
    (hq : nearOrigin A W Q) (z : L) (hz : 0 < w z) (he : w (t Q) = w z) :
    ∃ u : formalShell v W z⁻¹, formalShellPoint v W hE z⁻¹ u = Q := by
  cases Q with
  | zero =>
    rw [reductionParam,map_zero] at he
    exact (hz.ne' he.symm).elim
  | some x y h =>
    have hy := (reduction_pole_chart A W x y h.1 hq).2.2
    have hx := formal_pole_parameter A W x y h.1 hq
    rw [reductionParam] at he
    rw [map_inv₀,he] at hy
    rw [he] at hx
    refine ⟨⟨(x,y),?_,?_,h.1⟩,rfl⟩
    · rw [map_inv₀,inv_pow,←one_div]
      exact ((eq_div_iff (pow_ne_zero _ hz.ne')).mpr hx).le
    · rw [map_inv₀,inv_pow,←hy,inv_inv]

include hm h₁ in
theorem formal_log_surjective (hE : (W.map (A).subtype).IsElliptic) (z : L) (hz : w z ≤ c^2) :
    ∃ Q : U, formalLogHom v W m hm h₁ Q = z := by
  by_cases hz₀ : z = 0
  · exact ⟨0,(map_zero _).trans hz₀.symm⟩
  have hz₁ := (w).pos_iff.mpr hz₀
  obtain ⟨N,hN⟩ : ∃ N : ℕ, c^N < w z := by
    by_contra! he
    exact hz₀ (formal_power_zero v (m:L) z h₁ he)
  let D := formalLogHom v W m hm h₁
  choose Q hq using fun n => formal_log_approx v W m hm h₁ hE z hz (N+n)
  have he (n : ℕ) : w (z-D (Q n)) ≤ c^(N+n+2) := by
    rw [pow_add c (N+n) 2]
    exact hq n
  have hval (n : ℕ) : w (t (Q n).val) = w z := by
    have h : w (z-D (Q n)) < w z := by
      apply (hq n).trans_lt
      exact ((mul_le_of_le_one_right zero_le (pow_le_one₀ hm.le h₁.le)).trans
        (pow_right_anti₀ hm.le h₁.le (show N ≤ N+n by omega))).trans_lt hN
    have h' := formal_log_value v W m hm h₁ (Q n)
    change w (D (Q n)) = _ at h'
    rw [←h',show D (Q n) = z-(z-D (Q n)) by ring,(w).map_sub_eq_of_lt_left h]
  choose p hp using fun n => formal_log_shell v W hE (Q n).val (Q n).property.1 z hz₁ (hval n)
  let r (n : ℕ) := (m:L)^(N+n+2)
  have hr (n : ℕ) : w (r n) = c^(N+n+2) := map_pow _ _ _
  let S (n : ℕ) := {x : formalShell v W z⁻¹ |
    formalCoset v W hE z⁻¹ (r n) x = QuotientAddGroup.mk (Q n).val}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    have hr₁ : 0 < w (r n) := by rw [hr]; exact pow_pos hm _
    have hr₂ : w (r n) < 1 := by rw [hr]; exact pow_lt_one₀ hm.le h₁ (by omega)
    have hb : w (z:L)⁻¹ ≤ (w (r n))⁻¹ := by
      rw [map_inv₀,hr]
      apply (inv_le_inv₀ hz₁ (pow_pos hm _)).mpr
      exact (pow_right_anti₀ hm.le h₁.le (show N ≤ N+n+2 by omega)).trans hN.le
    exact (formal_coset_local v W hE _ _ hr₁ hr₂ hb).isClosed_fiber _
  have hmono (n : ℕ) : S (n+1) ⊆ S n := by
    intro x hx
    have hd : (Q (n+1)).val-(Q n).val ∈ formalSubgroup A W (w (r n)) := by
      refine ⟨(Q (n+1)-Q n).property.1,?_⟩
      have ht := (w).map_sub_le (he n) ((he (n+1)).trans (pow_right_anti₀ hm.le h₁.le (by omega)))
      rw [sub_sub_sub_cancel_left,←map_sub] at ht
      rw [hr]
      exact (formal_log_value v W m hm h₁ (Q (n+1)-Q n)).symm.trans_le ht
    have hs := QuotientAddGroup.eq_iff_sub_mem.mp hx
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [←sub_add_sub_cancel _ (Q (n+1)).val]
    apply (formalSubgroup A W (w (r n))).add_mem _ hd
    exact ⟨hs.1,hs.2.trans (by rw [hr,hr]; exact pow_right_anti₀ hm.le h₁.le (by omega))⟩
  have hn (n : ℕ) : (S n).Nonempty := ⟨p n,congrArg QuotientAddGroup.mk (hp n)⟩
  let : CompactSpace (formalShell v W z⁻¹) := isCompact_iff_compactSpace.mp (formal_shell_compact v W _)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hmono hn
    (hclosed 0).isCompact hclosed
  let T := formalShellPoint v W hE z⁻¹ x
  have ht (n : ℕ) : T-(Q n).val ∈ formalSubgroup A W (w (r n)) :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Set.mem_iInter.mp hx n)
  have hT : T ∈ U := by
    have h₀ := ht 0
    have hh : T-(Q 0).val ∈ U := ⟨h₀.1,h₀.2.trans ((hr 0).trans_le
      (pow_right_anti₀ hm.le h₁.le (by omega)))⟩
    exact (sub_add_cancel T (Q 0).val) ▸ (U).add_mem hh (Q 0).property
  refine ⟨⟨T,hT⟩,?_⟩
  apply sub_eq_zero.mp
  apply formal_power_zero v (m:L) _ h₁
  intro n
  let Y : U := ⟨T,hT⟩
  have hq' := (ht n).2
  rw [hr] at hq'
  have h₀ : w (D Y-D (Q n)) ≤ c^(N+n+2) := by
    rw [←map_sub]
    exact (formal_log_value v W m hm h₁ (Y-Q n)).trans_le hq'
  change w (D Y-z) ≤ _
  rw [show D Y-z = D Y-D (Q n) - (z-D (Q n)) by ring]
  exact ((w).map_sub_le h₀ (he n)).trans (pow_right_anti₀ hm.le h₁.le (by omega))

end SelmerRank.HigherRecord
