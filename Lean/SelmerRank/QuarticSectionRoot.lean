import SelmerRank.QuarticScaledArch

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve Filter
open scoped Classical Topology

namespace SelmerRank.QuarticPoint

/-- The locus with three distinct real roots. -/
def threeReal (A B : ℝ) : Prop := 4*A^3 + 27*B^2 < 0

theorem threeReal_iff (W : WeierstrassCurve ℝ) [W.IsShortNF] :
    threeReal W.a₄ W.a₆ ↔ 0 < W.Δ := by
  rw [Δ_of_isShortNF]
  unfold threeReal
  constructor <;> intro h <;> linarith

def archRealCurve (A B : ℝ) : WeierstrassCurve ℝ := ⟨0,0,0,A,B⟩

instance (A B : ℝ) : (archRealCurve A B).IsShortNF := ⟨rfl,rfl,rfl⟩

theorem threeReal.triple {A B : ℝ} (h : threeReal A B) :
    Nonempty (RealRootTriple (archRealCurve A B)) := by
  have hp := (threeReal_iff (archRealCurve A B)).mp h
  let : (archRealCurve A B).IsElliptic :=
    (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hp.ne')
  exact realRoot_triple _ hp

/-- Totalize by zero off the locus where a second representative is used. -/
def archLeast (A B : ℝ) : ℝ := if h : threeReal A B then h.triple.some.a else 0

def archLowestGraph (A B x : ℝ) : Prop :=
  x^3 + A*x + B = 0 ∧ x < 0 ∧ 0 < 3*x^2 + A

theorem RealRootTriple.lowestGraph {W : WeierstrassCurve ℝ} (t : RealRootTriple W) :
    archLowestGraph W.a₄ W.a₆ t.a := by
  have hf := t.factor (t.a+1)
  have ha := t.root_a
  have hs := t.sum
  have he : 3*t.a^2 + W.a₄ = (t.a-t.b)*(t.a-t.c) := by
    unfold shortRhs at hf ha
    linear_combination hf-ha-hs
  refine ⟨t.root_a,by linarith [t.ab,t.bc],?_⟩
  rw [he]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr t.ab) (sub_neg.mpr (t.ab.trans t.bc))

theorem cubic_mono_below {A B x y : ℝ} (hx : x < 0) (hd : 0 < 3*x^2+A) (hy : y ≤ x) :
    y^3+A*y+B ≤ x^3+A*x+B := by
  have he : x^3+A*x+B-(y^3+A*y+B) = (x-y)*(3*x^2+A+(x-y)*(-y-2*x)) := by ring
  rw [← sub_nonneg,he]
  have h := sub_nonneg.mpr hy
  exact mul_nonneg h (add_nonneg hd.le (mul_nonneg h (by linarith)))

theorem archLowestGraph.least {A B x : ℝ} (h : archLowestGraph A B x) :
    IsLeast {u : ℝ | u^3+A*u+B = 0} x := by
  refine ⟨h.1,?_⟩
  intro y hy
  change y^3+A*y+B = 0 at hy
  by_contra! hx
  have e : x^3+A*x+B-(y^3+A*y+B) = (x-y)*(3*x^2+A+(x-y)*(-y-2*x)) := by ring
  have p := sub_pos.mpr hx
  have hq := mul_pos p (add_pos_of_pos_of_nonneg h.2.2
    (mul_nonneg p.le (show 0 ≤ -y-2*x by linarith [h.2.1])))
  rw [← e,h.1,hy,sub_zero] at hq
  exact lt_irrefl _ hq

theorem archLeast_graph {A B : ℝ} (h : threeReal A B) :
    archLowestGraph A B (archLeast A B) := by
  rw [archLeast,dite_eq_left h]
  exact h.triple.some.lowestGraph

theorem archLeast_iff {A B x : ℝ} (h : threeReal A B) :
    x = archLeast A B ↔ archLowestGraph A B x := by
  constructor
  · rintro rfl
    exact archLeast_graph h
  · intro hx
    exact hx.least.unique (archLeast_graph h).least

theorem RealRootTriple.archLeast_eq {W : WeierstrassCurve ℝ} (t : RealRootTriple W)
    (h : threeReal W.a₄ W.a₆) : archLeast W.a₄ W.a₆ = t.a :=
  ((archLeast_iff h).mpr t.lowestGraph).symm

theorem isOpen_threeReal : IsOpen {p : ℝ × ℝ | threeReal p.1 p.2} :=
  isOpen_lt (f := fun p : ℝ × ℝ => 4*p.1^3+27*p.2^2) (by fun_prop) continuous_const

theorem continuousAt_archLeast (p : ℝ × ℝ) (hp : threeReal p.1 p.2) :
    ContinuousAt (fun z : ℝ × ℝ => archLeast z.1 z.2) p := by
  let t := hp.triple.some
  have ha : archLeast p.1 p.2 = t.a := t.archLeast_eq hp
  have ho : ∀ᶠ z : ℝ × ℝ in 𝓝 p, threeReal z.1 z.2 := isOpen_threeReal.mem_nhds hp
  apply tendsto_order.2
  constructor
  · intro l hl
    change l < archLeast p.1 p.2 at hl
    rw [ha] at hl
    have h0 := hl.trans t.lowestGraph.2.1
    have hd : 0 < 3*l^2+p.1 := by
      have hd' : 0 < 3*t.a^2+p.1 := t.lowestGraph.2.2
      nlinarith [t.lowestGraph.2.1]
    have hf : l^3 + p.1*l + p.2 < 0 := by
      change shortRhs (archRealCurve _ _) l < 0
      rw [t.factor]
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr hl)
        (sub_neg.mpr (hl.trans t.ab))) (sub_neg.mpr (hl.trans (t.ab.trans t.bc)))
    have hde : ∀ᶠ z : ℝ × ℝ in 𝓝 p, 0 < 3*l^2 + z.1 :=
      (isOpen_lt continuous_const (g := fun z : ℝ × ℝ => 3*l^2+z.1) (by fun_prop)).mem_nhds hd
    have hfe : ∀ᶠ z : ℝ × ℝ in 𝓝 p, l^3 + z.1*l + z.2 < 0 :=
      (isOpen_lt (f := fun z : ℝ × ℝ => l^3+z.1*l+z.2) (by fun_prop) continuous_const).mem_nhds hf
    filter_upwards [ho,hde,hfe] with z hz hd' hf'
    by_contra! he
    have hm := cubic_mono_below (B := z.2) h0 hd' he
    exact (hm.trans_lt hf').ne (archLeast_graph hz).1
  · intro u hu
    change archLeast p.1 p.2 < u at hu
    rw [ha] at hu
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hu t.ab)
    obtain ⟨hru,hrb⟩ := lt_min_iff.mp hr'
    have hf : 0 < r^3 + p.1*r + p.2 := by
      change 0 < shortRhs (archRealCurve _ _) r
      rw [t.factor]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hr)
        (sub_neg.mpr hrb)) (sub_neg.mpr (hrb.trans t.bc))
    have hfe : ∀ᶠ z : ℝ × ℝ in 𝓝 p, 0 < r^3 + z.1*r + z.2 :=
      (isOpen_lt continuous_const (g := fun z : ℝ × ℝ => r^3+z.1*r+z.2) (by fun_prop)).mem_nhds hf
    filter_upwards [ho,hfe] with z hz hf'
    let v := hz.triple.some
    change archLeast z.1 z.2 < u
    rw [show archLeast z.1 z.2 = v.a from v.archLeast_eq hz]
    by_contra! he
    have hrz := hru.trans_le he
    change 0 < shortRhs (archRealCurve _ _) r at hf'
    rw [v.factor] at hf'
    exact hf'.not_ge (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr hrz)
      (sub_neg.mpr (hrz.trans v.ab))) (sub_neg.mpr (hrz.trans (v.ab.trans v.bc)))).le

theorem measurable_archLeast :
    Measurable (fun z : ℝ × ℝ => archLeast z.1 z.2) := by
  let S := {p : ℝ × ℝ | threeReal p.1 p.2}
  let f := fun z : ℝ × ℝ => archLeast z.1 z.2
  have hc : ContinuousOn f S := fun z hz => (continuousAt_archLeast z hz).continuousWithinAt
  have he : f = S.piecewise f (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ S
    · exact (Set.piecewise_eq_of_mem _ _ _ hz).symm
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
      exact dite_eq_right hz
  change Measurable f
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn isOpen_threeReal.measurableSet

end SelmerRank.QuarticPoint
