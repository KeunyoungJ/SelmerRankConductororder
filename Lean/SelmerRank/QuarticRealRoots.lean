import SelmerRank.QuarticGeneralKummerMass
import Mathlib.FieldTheory.IsRealClosed.Real

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.QuarticPoint
variable {F : Type} [Field F] [CharZero F]

theorem torsion_card_from_roots (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] :
    Nat.card (Torsion W) = (cubicRootsPoly W.a₄ W.a₆).roots.toFinset.card + 1 := by
  let e := (Equiv.ofBijective _ (branch_bijective W)).trans
    (trivialQuarticRootsEquiv W.a₄ W.a₆).symm
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]

structure RealRootTriple (W : WeierstrassCurve ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a < b
  bc : b < c
  sum : a+b+c=0
  factor : ∀ x : ℝ, shortRhs W x = (x-a)*(x-b)*(x-c)

variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

omit [W.IsShortNF] [W.IsElliptic] in
theorem realRoot_exists : ∃ a, shortRhs W a=0 := by
  obtain ⟨a,ha⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f:=cubicRootsPoly W.a₄ W.a₆)
    (by rw [cubicRootsPoly_degree]; exact ⟨1,rfl⟩)
  rw [Polynomial.IsRoot.def,cubicRootsPoly_eval] at ha
  exact ⟨a,ha⟩

omit [W.IsElliptic] in
theorem realRoot_discriminant (a : ℝ) (ha : shortRhs W a = 0) :
    W.Δ = 16*(3*a^2+W.a₄)^2*(-3*a^2-4*W.a₄) := by
  rw [Δ_of_isShortNF]
  unfold shortRhs at ha
  rw [show W.a₆ = -a^3-W.a₄*a by linear_combination ha]
  ring

omit [W.IsShortNF] [W.IsElliptic] in
theorem realRoot_factor (a : ℝ) (ha : shortRhs W a = 0) (x : ℝ) :
    shortRhs W x = (x-a)*(((2*x+a)^2-(-3*a^2-4*W.a₄))/4) := by
  unfold shortRhs at *
  linear_combination ha

omit [W.IsElliptic] in
theorem realRoot_single (hn : W.Δ < 0) :
    ∃ a, shortRhs W a=0 ∧ 0 < shortTangentNumerator W a ∧
      (∀ x : ℝ, shortRhs W x=0 ↔ x=a) ∧ (∀ x : ℝ, 0 ≤ shortRhs W x → a ≤ x) ∧
      ∀ x : ℝ, a < x → 0 < shortRhs W x := by
  obtain ⟨a,ha⟩ := realRoot_exists W
  rw [realRoot_discriminant W a ha] at hn
  have hd : -3*a^2-4*W.a₄ < 0 := by
    by_contra! h
    exact hn.not_ge (mul_nonneg (by positivity) h)
  have hp (x : ℝ) : 0 < ((2*x+a)^2-(-3*a^2-4*W.a₄))/4 :=
    div_pos (sub_pos.mpr (hd.trans_le (sq_nonneg _))) (by norm_num)
  refine ⟨a,ha,by unfold shortTangentNumerator; nlinarith [sq_nonneg a],?_,?_,?_⟩
  · intro x
    rw [realRoot_factor W a ha,mul_eq_zero,or_iff_left (hp x).ne',sub_eq_zero]
  · intro x h
    rw [realRoot_factor W a ha] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (hp x))
  · intro x h
    rw [realRoot_factor W a ha]
    exact mul_pos (sub_pos.mpr h) (hp x)

theorem realRoot_triple (hn : 0 < W.Δ) : Nonempty (RealRootTriple W) := by
  obtain ⟨a,ha⟩ := realRoot_exists W
  let D := -3*a^2-4*W.a₄
  have hd : 0 < D := by
    rw [realRoot_discriminant W a ha] at hn
    by_contra! h
    exact hn.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  let b := (-a-Real.sqrt D)/2
  let c := (-a+Real.sqrt D)/2
  have hbc : b < c := by unfold b c; linarith [Real.sqrt_pos.mpr hd]
  have hs : a+b+c = 0 := by unfold b c; ring
  have hfac (x : ℝ) : shortRhs W x = (x-a)*(x-b)*(x-c) := by
    rw [realRoot_factor W a ha]
    change (x-a)*(((2*x+a)^2-D)/4) = _
    unfold b c
    linear_combination (x-a)/4 * (Real.sq_sqrt hd.le)
  have hne : (a-b)*(a-c) ≠ 0 := by
    have hh : 3*a^2+W.a₄=(a-b)*(a-c) := by
      have hx := hfac (a+1)
      unfold shortRhs at hx ha
      linear_combination hx-ha-hs
    rw [←hh]
    exact cubicRoot_derivative_ne_zero _ _ a (canonical_nonsingular W) ha
  have hab := sub_ne_zero.mp (mul_ne_zero_iff.mp hne).1
  have hac := sub_ne_zero.mp (mul_ne_zero_iff.mp hne).2
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨⟨a,b,c,h,hbc,hs,hfac⟩⟩
  rcases lt_or_gt_of_ne hac with h'|h'
  · exact ⟨⟨b,a,c,h,h',by linarith,fun x=>by rw [hfac]; ring⟩⟩
  · exact ⟨⟨b,c,a,hbc,h',by linarith,fun x=>by rw [hfac]; ring⟩⟩

namespace RealRootTriple
variable {W} (t : RealRootTriple W)

omit [W.IsShortNF] [W.IsElliptic] in
theorem root_a : shortRhs W t.a = 0 := by simp [t.factor]
omit [W.IsShortNF] [W.IsElliptic] in
theorem root_c : shortRhs W t.c = 0 := by simp [t.factor]

omit [W.IsShortNF] [W.IsElliptic] in
theorem pos_c : 0 < shortTangentNumerator W t.c := by
  have hf := t.factor (t.c+1)
  have hc := t.root_c
  have hs := t.sum
  have he : shortTangentNumerator W t.c = (t.c-t.a)*(t.c-t.b) := by
    unfold shortRhs at hf hc
    unfold shortTangentNumerator
    linear_combination hf-hc-hs
  rw [he]
  exact mul_pos (sub_pos.mpr (t.ab.trans t.bc)) (sub_pos.mpr t.bc)

omit [W.IsShortNF] [W.IsElliptic] in
theorem above (u : ℝ) (h : t.c < u) : 0 < shortRhs W u := by
  rw [t.factor]
  exact mul_pos (mul_pos (sub_pos.mpr (t.ab.trans (t.bc.trans h))) (sub_pos.mpr (t.bc.trans h)))
    (sub_pos.mpr h)

omit [W.IsShortNF] [W.IsElliptic] in
theorem below (u : ℝ) (h : u < t.c) (hu : 0 ≤ shortRhs W u) : u ≤ t.b := by
  by_contra! hbu
  rw [t.factor] at hu
  exact hu.not_gt (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (t.ab.trans hbu)) (sub_pos.mpr hbu)) (sub_neg.mpr h))

omit [W.IsShortNF] [W.IsElliptic] in
theorem roots (x : ℝ) : shortRhs W x=0 ↔ x=t.a ∨ x=t.b ∨ x=t.c := by
  rw [t.factor,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero,or_assoc]

omit [W.IsShortNF] [W.IsElliptic] in
theorem least : IsLeast {x | shortRhs W x = 0} t.a := by
  refine ⟨t.root_a,?_⟩
  intro x hx
  rcases (t.roots x).mp hx with rfl|rfl|rfl
  · exact le_rfl
  · exact t.ab.le
  · exact (t.ab.trans t.bc).le

end RealRootTriple

theorem torsion_card_real_neg (hn : W.Δ < 0) : Nat.card (Torsion W) = 2 := by
  obtain ⟨a,_,_,ha,_,_⟩ := realRoot_single W hn
  have hs : (cubicRootsPoly W.a₄ W.a₆).roots.toFinset = {a} := by
    ext x
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _),
      Polynomial.IsRoot.def,cubicRootsPoly_eval,Finset.mem_singleton]
    exact ha x
  rw [torsion_card_from_roots,hs,Finset.card_singleton]

theorem torsion_card_real_pos (hn : 0 < W.Δ) : Nat.card (Torsion W) = 4 := by
  obtain ⟨t⟩ := realRoot_triple W hn
  have hs : (cubicRootsPoly W.a₄ W.a₆).roots.toFinset = {t.a,t.b,t.c} := by
    ext x
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _),
      Polynomial.IsRoot.def,cubicRootsPoly_eval,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    exact t.roots x
  rw [torsion_card_from_roots,hs]
  simp [t.ab.ne,t.bc.ne,(t.ab.trans t.bc).ne]

end SelmerRank.QuarticPoint
