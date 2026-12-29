import SelmerRank.HigherRayCount
import SelmerRank.CubicRayClass

/-! Positive representatives of congruence classes in an integral ideal. -/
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

theorem ray_positive_lattice (J : IntegralContent K) :
    ∃ a : 𝓞 K, a ∈ J.val ∧ ∀ v, 0 < (embed a).1 v := by
  let L := lattice J
  let b := (IsZLattice.basis L).ofZLatticeBasis ℝ L
  obtain ⟨r,hr⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let R := ‖(coords K).symm.toContinuousLinearMap‖ * r
  let p : mixedSpace K := (fun _ => R+1,0)
  let z := ZSpan.floor b (coords K p)
  have hz : z.val ∈ L := by rw [← Basis.ofZLatticeBasis_span ℝ L (IsZLattice.basis L)]; exact z.property
  obtain ⟨a,ha,he⟩ := lattice_exists J hz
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
  change ‖R+1-(embed a).1 v‖ ≤ R at hs
  rw [Real.norm_eq_abs,abs_le] at hs
  linarith

theorem ray_positive_lift {J B : IntegralContent K} (h : IsCoprime J.val B.val) :
    ∃ a : 𝓞 K, a ∈ J.val ∧ Ideal.Quotient.mk B.val a = 1 ∧ a ≠ 0 ∧
      ∀ v, 0 < (embed a).1 v := by
  obtain ⟨x,hx,he⟩ := exists_lift h 1
  obtain ⟨a,ha,hp⟩ := ray_positive_lattice (J*B)
  rw [Submonoid.coe_mul,Ideal.mul_eq_inf_of_isCoprime h,Ideal.mem_inf] at ha
  have hb (v : RealPlaces K) : ∃ n : ℕ, 0 < (embed x).1 v + (n:ℝ)*(embed a).1 v := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-(embed x).1 v / (embed a).1 v)
    exact ⟨n,by linarith [(div_lt_iff₀ (hp v)).mp hn]⟩
  choose n hn using hb
  let m := ∑ v, n v
  have hs (l : ℕ) (hl : m ≤ l) (v : RealPlaces K) : 0 < (embed (x + l • a)).1 v := by
    rw [map_add,map_nsmul]
    change 0 < (embed x).1 v + l • (embed a).1 v
    rw [nsmul_eq_mul]
    have hle : n v ≤ l := (Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans hl
    exact (hn v).trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (hp v).le) _)
  have ht (l : ℕ) (hl : m ≤ l) (hz : x + l • a ≠ 0) :
      ∃ a : 𝓞 K, a ∈ J.val ∧ Ideal.Quotient.mk B.val a = 1 ∧ a ≠ 0 ∧
      ∀ v, 0 < (embed a).1 v := by
    refine ⟨_,J.val.add_mem hx (J.val.nsmul_mem ha.1 l),?_,hz,hs l hl⟩
    rw [map_add,map_nsmul,he,Ideal.Quotient.eq_zero_iff_mem.mpr ha.2,smul_zero,add_zero]
  by_cases hz : x + m • a = 0
  · by_cases h₀ : a = 0
    · rw [h₀,smul_zero,add_zero] at hz
      have hJ : J.val ≠ ⊥ := nonZeroDivisors.ne_zero J.property
      obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have h' : (1:𝓞 K ⧸ B.val) = 0 := by rw [← he,hz,map_zero]
      refine ⟨b,hb,?_,hb',?_⟩
      · rw [h']
        exact (mul_one _).symm.trans (by rw [h',mul_zero])
      · intro v
        rw [h₀,map_zero] at hp
        exact (lt_irrefl _ (hp v)).elim
    exact ht (m+1) (Nat.le_succ _) (by rw [succ_nsmul,← add_assoc,hz,zero_add]; exact h₀)
  exact ht m le_rfl hz

end SelmerRank.HigherRecord

