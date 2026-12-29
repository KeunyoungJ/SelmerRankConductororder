import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set Filter MulAction
open scoped Classical ENNReal Pointwise

namespace SelmerRank

/-- H lem:ar193: finite stabilizer mass on the quotient of the local
coset tuple by the rational stabilizer. -/
theorem finiteOrbit_stabilizer_mass (G J : Type) [Group G] [MulAction G J]
    [Finite G] [Finite J] :
    letI : Fintype (Quotient (orbitRel G J)) := Fintype.ofFinite _
    ∑ q : Quotient (orbitRel G J), (1:ℝ)/Nat.card (stabilizer G q.out) =
      (Nat.card J:ℝ)/Nat.card G := by
  let : Fintype (Quotient (orbitRel G J)) := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let (q : Quotient (orbitRel G J)) : Fintype (orbit G q.out) := Fintype.ofFinite _
  let (q : Quotient (orbitRel G J)) : Fintype (stabilizer G q.out) := Fintype.ofFinite _
  have hG : 0<(Nat.card G:ℝ) := by exact_mod_cast Nat.card_pos (α:=G)
  have hstab (q : Quotient (orbitRel G J)) : 0<(Nat.card (stabilizer G q.out):ℝ) :=
    by exact_mod_cast Nat.card_pos (α:=stabilizer G q.out)
  have h (q : Quotient (orbitRel G J)) : (1:ℝ)/Nat.card (stabilizer G q.out) =
      (Fintype.card (orbit G q.out):ℝ)/Nat.card G := by
    apply (div_eq_div_iff (hstab q).ne' hG.ne').mpr
    rw [one_mul,Nat.card_eq_fintype_card (α:=G),Nat.card_eq_fintype_card (α:=stabilizer G q.out)]
    exact_mod_cast (card_orbit_mul_card_stabilizer_eq_card_group G q.out).symm
  simp_rw [h,←Finset.sum_div]
  congr 1
  rw [←Nat.cast_sum, Nat.card_eq_fintype_card (α:=J),←Fintype.card_sigma]
  exact_mod_cast Fintype.card_congr (selfEquivSigmaOrbits G J).symm

section Unfold
variable {Γ A : Type} [Group Γ] [Countable Γ] [MeasurableSpace A] [MulAction Γ A]
    [MeasurableConstSMul Γ A] (μ : Measure A) [SMulInvariantMeasure Γ A μ]
    {F : Set A} (hF : IsFundamentalDomain Γ F μ)

include hF

/-- Unfold a nonnegative sum of translates over a fundamental
domain. This works for infinite arithmetic groups. -/
theorem fundamentalDomain_lintegral_translate (f : A→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g in F, (∑' γ : Γ,f (γ • g)) ∂μ = ∫⁻ g,f g ∂μ := by
  rw [lintegral_tsum (f:=fun (γ : Γ) (g : A)=>f (γ • g))
    (fun γ=>(hf.comp (measurable_const_smul γ)).aemeasurable)]
  exact (hF.lintegral_eq_tsum'' f).symm

theorem fundamentalDomain_lintegral_window (W : Set A) (hW : MeasurableSet W) :
    ∫⁻ g in F, (∑' γ : Γ,W.indicator (fun _=>(1:ℝ≥0∞)) (γ • g)) ∂μ = μ W := by
  rw [fundamentalDomain_lintegral_translate μ hF _ (measurable_const.indicator hW),
    lintegral_indicator hW, setLIntegral_one]

/-- The union over O orbit representatives of finitely many windows
has integral at most the sum of the whole-space window measures.
The windows may overlap and no multiplication of point cardinalities
by a number of orbits is required. -/
theorem fundamentalDomain_orbit_upper {O S : Type} [Fintype O] [Fintype S]
    (windows : O→S→Set A) (hw : ∀ o s, MeasurableSet (windows o s))
    (M : ℝ≥0∞) (hm : ∀ o s, μ (windows o s)≤M)
    (weight : A→ℝ≥0∞)
    (hweight : ∀ g∈F, weight g≤∑ o : O,∑ s : S,
      ∑' γ : Γ,(windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g)) :
    ∫⁻ g in F, weight g ∂μ ≤ (Fintype.card O:ℝ≥0∞)*(Fintype.card S:ℝ≥0∞)*M := by
  have hle : ∫⁻ g in F, weight g ∂μ ≤ ∫⁻ g in F, (∑ o : O,∑ s : S,
      ∑' γ : Γ,(windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g)) ∂μ :=
    lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem₀ hF.nullMeasurableSet] with g hg using hweight g hg)
  have hmeas (o : O) (s : S) : Measurable (fun g=>∑' γ : Γ,
    (windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g)) :=
    Measurable.tsum fun γ=>(measurable_const.indicator (hw o s)).comp (measurable_const_smul γ)
  refine hle.trans ?_
  rw [lintegral_finsetSum Finset.univ
    (f:=fun (o : O) g=>∑ s : S,∑' γ : Γ,(windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g))
    (fun o _=>Finset.measurable_sum _ fun s _=>hmeas o s)]
  have he (o : O) : (∫⁻ g in F, (∑ s : S,∑' γ : Γ,(windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g)) ∂μ) =
      ∑ s : S, μ (windows o s) := by
    rw [lintegral_finsetSum Finset.univ (f:=fun (s : S) g=>∑' γ : Γ,(windows o s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g))
      (fun s _=>hmeas o s)]
    exact Finset.sum_congr rfl fun s _=>fundamentalDomain_lintegral_window μ hF _ (hw o s)
  simp_rw [he]
  calc
    _ ≤ ∑ o : O,∑ _s : S,M := Finset.sum_le_sum fun o _=>Finset.sum_le_sum fun s _=>hm o s
    _ = _ := by simp [mul_assoc]

end Unfold

section GroupOrbit

variable {G X : Type} [Group G] [MulAction G X] (Γ : Subgroup G)

/-- A point is counted once even when several arithmetic group elements
send the chosen representative to it. -/
def orbitWindowCount (r : X) (u g : G) (W : Set G) : ℝ≥0∞ :=
  ∑' x : orbit Γ (u • r), if ∃ c ∈ W, x.val=g • (c • r) then 1 else 0

def orbitWindow (r : X) (u : G) (W : Set G) (s : stabilizer G r) : Set G :=
  (u*s.val) • W⁻¹

theorem orbitWindowCount_le (r : X) (u g : G) (W : Set G)
    [Finite (stabilizer G r)] :
    letI : Fintype (stabilizer G r) := Fintype.ofFinite _
    orbitWindowCount Γ r u g W ≤ ∑ s : stabilizer G r,
      ∑' γ : Γ, (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g) := by
  let : Fintype (stabilizer G r) := Fintype.ofFinite _
  choose γ hγ using fun x : orbit Γ (u • r) => x.property
  have hγ' : Function.Injective γ := by
    intro x y he
    apply Subtype.ext
    rw [←hγ x,←hγ y,he]
  let F (γ' : Γ) := ∑ s : stabilizer G r,
    (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (γ' • g)
  have hle (x : orbit Γ (u • r)) :
      (if ∃ c∈W,x.val=g • (c • r) then (1:ℝ≥0∞) else 0)≤F (γ x)⁻¹ := by
    split
    · rename_i hx
      obtain ⟨c,hc,hx'⟩ := hx
      have he : ((γ x:G)*u) • r=(g*c) • r := by
        simp only [mul_smul]
        exact (hγ x).trans hx'
      let s : stabilizer G r := ⟨((γ x:G)*u)⁻¹*(g*c),by
        change (((γ x:G)*u)⁻¹*(g*c)) • r=r
        rw [mul_smul,←he,inv_smul_smul]⟩
      have hm : (((γ x)⁻¹:Γ) • g) ∈ orbitWindow r u W s := by
        refine ⟨c⁻¹,by simpa using hc,?_⟩
        change (u*((((γ x:G)*u)⁻¹*(g*c))))*c⁻¹=(γ x:G)⁻¹*g
        group
      have hterm := Finset.single_le_sum (f:=fun s : stabilizer G r=>
        (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (((γ x)⁻¹:Γ) • g))
        (fun _ _=>zero_le) (Finset.mem_univ s)
      rwa [Set.indicator_of_mem hm] at hterm
    · exact zero_le
  unfold orbitWindowCount
  calc
    _ ≤ ∑' x : orbit Γ (u • r),F (γ x)⁻¹ := ENNReal.tsum_le_tsum hle
    _ ≤ ∑' γ' : Γ,F γ' := ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>hγ' (inv_injective h)) _
    _ = _ := by
      unfold F
      calc
        _ = ∑' γ' : Γ, ∑' s : stabilizer G r,
          (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (γ' • g) := by
          congr 1
          funext γ'
          rw [tsum_fintype]
        _ = ∑' s : stabilizer G r, ∑' γ' : Γ,
          (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (γ' • g) := ENNReal.tsum_comm
        _ = _ := by rw [tsum_fintype]

end GroupOrbit


section GroupIntegral
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [SMulInvariantMeasure G G μ] {F : Set G} (hF : IsFundamentalDomain Γ F μ)

include hF

theorem orbitWindowCount_integral_le (r : X) (u : G) (W : Set G)
    [Finite (stabilizer G r)] (hW : MeasurableSet W) :
    ∫⁻ g in F, orbitWindowCount Γ r u g W ∂μ ≤
      (Nat.card (stabilizer G r):ℝ≥0∞)*μ W⁻¹ := by
  let : Fintype (stabilizer G r) := Fintype.ofFinite _
  have hm (s : stabilizer G r) : MeasurableSet (orbitWindow r u W s) := hW.inv.const_smul _
  have he (s : stabilizer G r) : μ (orbitWindow r u W s)=μ W⁻¹ :=
    measure_smul μ _ _
  have h := fundamentalDomain_orbit_upper μ hF (fun (_ : Unit) (s : stabilizer G r)=>orbitWindow r u W s)
    (fun _ s=>hm s) (μ W⁻¹) (fun _ s=>(he s).le)
    (fun g=>orbitWindowCount Γ r u g W) (fun g _=>by simpa using orbitWindowCount_le Γ r u g W)
  rw [Nat.card_eq_fintype_card (α:=stabilizer G r)]
  simpa using h

/-- Integrated point and orbit errors. The actual counting sets may
depend on g, but the large-bad point set is contained in a fixed box.
Only the small-bad part uses the orbit-window integral. -/
theorem pointOrbit_integral_le {O : Type} [Fintype O] (r : O→X) (u : O→G)
    (W : Set G) (hW : MeasurableSet W) (hfinite : ∀ o,Finite (stabilizer G (r o)))
    (M N : ℝ≥0∞) (hstab : ∀ o,(Nat.card (stabilizer G (r o)):ℝ≥0∞)≤M)
    (weight : G→ℝ≥0∞)
    (hle : ∀ g∈F,weight g≤N+∑ o,orbitWindowCount Γ (r o) (u o) g W) :
    ∫⁻ g in F,weight g ∂μ ≤ N*μ F+(Fintype.card O:ℝ≥0∞)*M*μ W⁻¹ := by
  -- Bound by measurable translate sums without assuming orbit-window
  -- counts themselves are measurable.
  let (o : O) : Finite (stabilizer G (r o)) := hfinite o
  let (o : O) : Fintype (stabilizer G (r o)) := Fintype.ofFinite _
  let f (o : O) (g : G) := ∑ s : stabilizer G (r o),∑' γ : Γ,
    (orbitWindow (r o) (u o) W s).indicator (fun _=>(1:ℝ≥0∞)) (γ • g)
  have hmeas (o : O) : Measurable (f o) :=
    Finset.measurable_sum _ fun s _=>Measurable.tsum
      (fun γ=> (measurable_const.indicator (hW.inv.const_smul _)).comp (measurable_const_smul γ))
  have hbound : ∫⁻ g in F,weight g ∂μ ≤ ∫⁻ g in F,(N+∑ o,f o g) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem₀ hF.nullMeasurableSet] with g hg
    exact (hle g hg).trans (add_le_add_right (Finset.sum_le_sum fun o _=>orbitWindowCount_le Γ (r o) (u o) g W) N)
  refine hbound.trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    lintegral_finsetSum _ (fun o _=>hmeas o)]
  apply add_le_add_right
  calc
    _ ≤ ∑ o : O,M*μ W⁻¹ := Finset.sum_le_sum fun o _=>by
      have he (s : stabilizer G (r o)) : μ (orbitWindow (r o) (u o) W s)=μ W⁻¹ := measure_smul μ _ _
      have hh := fundamentalDomain_orbit_upper μ hF (fun (_ : Unit) (s : stabilizer G (r o))=>
        orbitWindow (r o) (u o) W s) (fun _ _=>hW.inv.const_smul _)
        (μ W⁻¹) (fun _ s=>(he s).le) (f o) (fun g _=>by simp [f])
      have hh' : ∫⁻ g in F,f o g ∂μ ≤ (Nat.card (stabilizer G (r o)):ℝ≥0∞)*μ W⁻¹ := by
        rw [Nat.card_eq_fintype_card (α:=stabilizer G (r o))]
        simpa using hh
      exact hh'.trans (mul_le_mul' (hstab o) le_rfl)
    _ = _ := by simp [mul_assoc]

end GroupIntegral


section CountWindows
variable {G X Y O : Type} [Group G] [MulAction G X] [Fintype O] (Γ : Subgroup G)

theorem card_le_orbitWindowCount_sum (S : Finset Y) (r : O→X) (u : O→G)
    (p : ↥S→X) (hp : Function.Injective p) (i : ↥S→O) (g : G) (W : Set G)
    (horb : ∀ y,p y∈orbit Γ (u (i y) • r (i y)))
    (hW : ∀ y,∃ c∈W,p y = g • (c • r (i y))) :
    (S.card:ℝ≥0∞)≤∑ o : O,orbitWindowCount Γ (r o) (u o) g W := by
  let Z (o : O) := ↥(orbit Γ (u o • r o))
  let f (y : ↥S) : Σ o, Z o := ⟨i y,⟨p y,horb y⟩⟩
  have hi : Function.Injective f := fun y z he=>hp (congrArg (fun a : Σ o,Z o=>a.2.val) he)
  let mass (a : Σ o,Z o) : ℝ≥0∞ :=
    if ∃ c∈W,a.2.val=g • (c • r a.1) then 1 else 0
  have hm (y : ↥S) : mass (f y)=1 := ite_eq_left (hW y)
  calc
    _ = ∑' y : ↥S,mass (f y) := by simp [hm,tsum_fintype]
    _ ≤ ∑' z,mass z := ENNReal.tsum_comp_le_tsum_of_injective hi _
    _ = _ := by
      rw [ENNReal.tsum_sigma' mass,tsum_fintype]
      rfl

end CountWindows

end SelmerRank
