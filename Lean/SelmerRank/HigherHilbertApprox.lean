import SelmerRank.HigherHilbertRayPrincipal
import SelmerRank.CubicWeakApproximation
import SelmerRank.CubicRayClass

/-! Simultaneous approximation at the real and finite places. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

theorem ray_signed_lattice (J : IntegralContent K) (s : RealPlaces K → Bool) :
    ∃ a : 𝓞 K, a ∈ J.val ∧ ∀ v, 0 < (if s v then -(embed a).1 v else (embed a).1 v) := by
  let L := lattice J
  let b := (IsZLattice.basis L).ofZLatticeBasis ℝ L
  obtain ⟨r,hr⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let R := ‖(coords K).symm.toContinuousLinearMap‖ * r
  let p : mixedSpace K := (fun v => if s v then -(R+1) else R+1,0)
  let z := ZSpan.floor b (coords K p)
  have hz : z.val ∈ L := by rw [← Basis.ofZLatticeBasis_span ℝ L (IsZLattice.basis L)]; exact z.property
  obtain ⟨a,ha,he⟩ := CubicRayGeometry.lattice_exists J hz
  have hq : ‖p - embed a‖ ≤ R := by
    have hR := hr _ (ZSpan.fract_mem_fundamentalDomain b (coords K p))
    rw [ZSpan.fract_apply,← show coords K (embed a) = z.val from he] at hR
    have ht := ((coords K).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    rw [ContinuousLinearEquiv.coe_coe,map_sub,(coords K).symm_apply_apply,(coords K).symm_apply_apply] at ht
    exact ht
  refine ⟨a,ha,fun v => ?_⟩
  have hs : ‖(p - embed a).1 v‖ ≤ R :=
    (norm_le_pi_norm _ _).trans ((norm_fst_le _).trans hq)
  change ‖(if s v then -(R+1) else R+1)-(embed a).1 v‖ ≤ R at hs
  rw [Real.norm_eq_abs,abs_le] at hs
  cases h : s v <;> simp only [h, Bool.false_eq_true, ite_false,ite_true] at hs ⊢ <;> linarith

theorem ray_signed_lift (B : IntegralContent K) (s : RealPlaces K → Bool) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ Ideal.Quotient.mk B.val a = 1 ∧
      ∀ v, 0 < (if s v then -(embed a).1 v else (embed a).1 v) := by
  obtain ⟨x,hx,hp⟩ := ray_signed_lattice B s
  by_cases hz : x = 0
  · refine ⟨1,one_ne_zero,map_one _,fun v => ?_⟩
    have h := hp v
    rw [hz,map_zero] at h
    simp at h
  have hb (v : RealPlaces K) : ∃ n : ℕ, 1 < (n:ℝ)*(if s v then -(embed x).1 v else (embed x).1 v) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(if s v then -(embed x).1 v else (embed x).1 v))
    exact ⟨n,(div_lt_iff₀ (hp v)).mp hn⟩
  choose n hn using hb
  let m := ∑ v, n v
  have hs (l : ℕ) (hl : m ≤ l) (v : RealPlaces K) :
      0 < (if s v then -(embed (1+l•x)).1 v else (embed (1+l•x)).1 v) := by
    have hle : n v ≤ l := (Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans hl
    have h := (hn v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (hp v).le)
    rw [map_add,map_nsmul]
    have e : (embed (1:𝓞 K)).1 v = 1 := by
      change (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v = 1
      rw [map_one,map_one]
      rfl
    change 0 < (if s v then -((embed (1:𝓞 K)).1 v + l • (embed x).1 v)
      else (embed (1:𝓞 K)).1 v + l • (embed x).1 v)
    rw [e,nsmul_eq_mul]
    cases hv : s v <;> simp only [hv, Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> linarith
  have ht (l : ℕ) (hl : m ≤ l) (h₀ : 1 + l • x ≠ 0) :
      ∃ a : 𝓞 K, a ≠ 0 ∧ Ideal.Quotient.mk B.val a = 1 ∧
      ∀ v, 0 < (if s v then -(embed a).1 v else (embed a).1 v) := by
    refine ⟨_,h₀,?_,hs l hl⟩
    rw [map_add,map_nsmul,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hx,smul_zero,add_zero]
  by_cases h₀ : 1 + m • x = 0
  · exact ht (m+1) (Nat.le_succ _) (by rw [succ_nsmul,←add_assoc,h₀,zero_add]; exact hz)
  exact ht m le_rfl h₀

theorem ray_finite_approx (S : Finset (FinitePrime K)) (m : S → ℕ) (hm : ∀ v, 0 < m v)
    (z : ∀ v : S, (LocalField v.val)ˣ) :
    ∃ x : Kˣ, ∀ v : S, localValuation v.val ((finiteUnitsMap v.val x).val/(z v).val-1) ≤ residueThreshold (m v) := by
  by_cases hs : S.Nonempty
  · let U := fun v : S => {a : LocalField v.val | localValuation v.val (a-1) ≤ residueThreshold (m v)}
    have hu (v : S) : IsOpen (U v) := localValuation_ball_open v.val (m v) 1
    obtain ⟨x,hx⟩ := CubicWeakApproximation.weak_approx S 1 (fun v _ => (z v).val)
      (fun v f => f 0 / (z v).val ∈ U v) (fun v => by
        have hU : IsOpen {f : Fin 1 → LocalField v.val | f 0 / (z v).val ∈ U v} :=
          (hu v).preimage ((continuous_apply (A:=fun _ : Fin 1 => LocalField v.val) (0:Fin 1)).div_const (z v).val)
        apply hU.mem_nhds
        change (z v).val/(z v).val ∈ U v
        rw [div_self (z v).ne_zero]
        change localValuation _ (1-1) ≤ _
        rw [sub_self,map_zero]
        exact zero_le)
    obtain ⟨v,hv⟩ := hs
    have h₀ : x 0 ≠ 0 := by
      intro he
      have h := hx ⟨v,hv⟩
      change localValuation v ((algebraMap K (LocalField v)) (x 0) / (z ⟨v,hv⟩).val - 1) ≤ _ at h
      rw [he,map_zero,zero_div,zero_sub,(localValuation v).map_neg,map_one] at h
      exact (residueThreshold_lt_one (hm ⟨v,hv⟩)).not_ge h
    exact ⟨Units.mk0 _ h₀,hx⟩
  exact ⟨1,fun v => (hs ⟨v.val,v.property⟩).elim⟩

theorem ray_arch_approx (S : Finset (FinitePrime K)) (m : S → ℕ) (x : Kˣ)
    (p : RealPlaces K → Bool) :
    ∃ a : Kˣ, (∀ v : S, localValuation v.val ((finiteUnitsMap v.val a).val-1) ≤ residueThreshold (m v)) ∧
      ∀ v : RealPlaces K, (v.val.embedding_of_isReal v.property (x*a).val < 0 ↔ p v = true) := by
  let r := fun v : RealPlaces K => v.val.embedding_of_isReal v.property x.val
  obtain ⟨a,ha,hq,hp⟩ := ray_signed_lift (rayModulus S m) (fun v => Bool.xor (decide (r v < 0)) (p v))
  refine ⟨rayUnit a ha,?_,fun v => ?_⟩
  · intro v
    have hb : a - 1 ∈ (rayModulus S m).val := Ideal.Quotient.eq.mp (hq.trans (map_one _).symm)
    have hh := (v.val.intValuation_le_pow_iff_mem _ (m v)).mpr (ray_modulus_le S m v hb)
    rw [←v.val.valuation_of_algebraMap (K:=K),←localValuation_algebraMap] at hh
    change localValuation v.val (algebraMap K _ (algebraMap (𝓞 K) K (a-1))) ≤ _ at hh
    rw [map_sub (algebraMap (𝓞 K) K),map_one,map_sub (algebraMap K (LocalField v.val)),map_one] at hh
    exact hh
  · have hx := hp v
    change 0 < (if _ then -(mixedEmbedding K (algebraMap (𝓞 K) K a)).1 v
      else (mixedEmbedding K (algebraMap (𝓞 K) K a)).1 v) at hx
    rw [mixedEmbedding_apply_isReal] at hx
    have h₀ : r v ≠ 0 := (map_ne_zero_iff _ (v.val.embedding_of_isReal v.property).injective).mpr x.ne_zero
    rw [Units.val_mul,map_mul]
    change r v * v.val.embedding_of_isReal v.property (algebraMap (𝓞 K) K a) < 0 ↔ _
    rcases lt_or_gt_of_ne h₀ with h|h <;> cases hv : p v <;>
      simp [h,h.not_gt,hv] at hx ⊢
    all_goals nlinarith

theorem ray_approx (S : Finset (FinitePrime K)) (m : S → ℕ) (hm : ∀ v, 0 < m v)
    (z : ∀ v : S, (LocalField v.val)ˣ) (p : RealPlaces K → Bool) :
    ∃ x : Kˣ, (∀ v : S, localValuation v.val ((finiteUnitsMap v.val x).val/(z v).val-1) ≤ residueThreshold (m v)) ∧
      ∀ v : RealPlaces K, (v.val.embedding_of_isReal v.property x.val < 0 ↔ p v = true) := by
  obtain ⟨x,hx⟩ := ray_finite_approx S m hm z
  obtain ⟨a,ha,hs⟩ := ray_arch_approx S m x p
  refine ⟨x*a,fun v => ?_,hs⟩
  let w := localValuation v.val
  let b := (finiteUnitsMap v.val x).val / (z v).val
  let c := (finiteUnitsMap v.val a).val
  have h₁ : w b = 1 := hilbert_one_near v.val (m v) (hm v) _ (hx v)
  rw [map_mul,Units.val_mul,show (finiteUnitsMap v.val x).val * (finiteUnitsMap v.val a).val / (z v).val - 1 = b*(c-1)+(b-1) from by
    unfold b c; ring]
  apply (w.map_add _ _).trans
  rw [map_mul,h₁,one_mul]
  exact max_le (ha v) (hx v)

end SelmerRank.HigherRecord

