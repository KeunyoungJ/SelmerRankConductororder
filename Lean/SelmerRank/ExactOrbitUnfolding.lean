import SelmerRank.OrbitAveraging

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set MulAction
open scoped Classical ENNReal Pointwise

namespace SelmerRank
variable {G X : Type} [Group G] [MulAction G X]

/-- The fiber over `g • x` is the left coset `g * stabilizer G x`.
This includes infinite arithmetic groups. -/
def orbitFiberEquiv (x : X) : (orbit G x × stabilizer G x) ≃ G := by
  let r (y : orbit G x) : G := y.property.choose
  have hr (y : orbit G x) : r y • x=y.val := y.property.choose_spec
  let f (y : orbit G x × stabilizer G x) : G := r y.1 * y.2.val
  refine Equiv.ofBijective f ⟨fun y z h=>?_,fun g=>?_⟩
  · have h₀ : y.1=z.1 := by
      apply Subtype.ext
      have he := congrArg (fun g : G=>g • x) h
      change (r y.1*y.2.val) • x=(r z.1*z.2.val) • x at he
      rw [mul_smul,mul_smul,y.2.property,z.2.property,hr,hr] at he
      exact he
    apply Prod.ext h₀
    apply Subtype.ext
    change r y.1*y.2.val=r z.1*z.2.val at h
    rw [h₀] at h
    exact mul_left_cancel h
  · let y : orbit G x := ⟨g • x,⟨g,rfl⟩⟩
    let s : stabilizer G x := ⟨(r y)⁻¹*g,by
      change ((r y)⁻¹*g) • x=x
      rw [mul_smul,←show r y • x=g • x from hr y,inv_smul_smul]⟩
    exact ⟨⟨y,s⟩,by dsimp [f,s]; group⟩

theorem orbitFiberEquiv_spec (x : X) (t : orbit G x × stabilizer G x) :
    orbitFiberEquiv x t • x=t.1.val := by
  change (t.1.property.choose*t.2.val) • x=t.1.val
  rw [mul_smul,t.2.property]
  exact t.1.property.choose_spec

theorem orbit_tsum_eq (x : X) [Finite (stabilizer G x)] (w : X→ℝ≥0∞) :
    (∑' g : G,w (g • x)) = (Nat.card (stabilizer G x):ℝ≥0∞) * ∑' y : orbit G x,w y.val := by
  let : Fintype (stabilizer G x) := Fintype.ofFinite _
  rw [←(orbitFiberEquiv x).tsum_eq]
  simp_rw [orbitFiberEquiv_spec]
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
  rw [←ENNReal.tsum_mul_left,Nat.card_eq_fintype_card]
  simp

def windowMultiplicity (r f : X) (g : G) (W : Set G) : ℝ≥0∞ :=
  Nat.card {h : G // h∈W ∧ f=g • (h • r)}

theorem windowMultiplicity_eq (r : X) (u g : G) (W : Set G)
    [Finite (stabilizer G r)] :
    windowMultiplicity r (u • r) g W =
      ∑' s : stabilizer G r, W.indicator (fun _=>(1:ℝ≥0∞)) (g⁻¹*u*s.val) := by
  let T := stabilizer G r
  let : Fintype T := Fintype.ofFinite _
  let P := {s : T | g⁻¹*u*s.val ∈ W}
  let f : P → {h : G // h∈W ∧ u • r=g • (h • r)} :=
    fun s=>⟨g⁻¹*u*s.val.val,s.property,by
      rw [←mul_smul,show g*(g⁻¹*u*s.val.val)=u*s.val.val by group,mul_smul,s.val.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      apply Subtype.ext
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val h)
    · intro h
      let s : T := ⟨u⁻¹*g*h.val,by
        change (u⁻¹*g*h.val) • r=r
        rw [mul_smul,mul_smul,←h.property.2,inv_smul_smul]⟩
      have hs : g⁻¹*u*s.val=h.val := by dsimp [s]; group
      exact ⟨⟨s,by change g⁻¹*u*s.val∈W; rw [hs]; exact h.property.1⟩,Subtype.ext hs⟩
  let e := Equiv.ofBijective f hf
  unfold windowMultiplicity
  rw [←Nat.card_congr e,tsum_fintype]
  have hcard : Nat.card P=(Finset.univ.filter fun s : T=>g⁻¹*u*s.val∈W).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  rw [hcard,Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : g⁻¹*u*s.val∈W <;> simp [hs]

theorem windowMultiplicity_translate (r : X) (u g γ : G) (W : Set G)
    [Finite (stabilizer G r)] :
    windowMultiplicity r (γ • (u • r)) g W =
      ∑' s : stabilizer G r, (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) (γ⁻¹*g) := by
  rw [←mul_smul,windowMultiplicity_eq]
  apply tsum_congr
  intro s
  have he : g⁻¹*(γ*u)*s.val ∈ W ↔ γ⁻¹*g ∈ orbitWindow r u W s := by
    constructor
    · intro h
      refine ⟨(g⁻¹*(γ*u)*s.val)⁻¹,by simpa using h,?_⟩
      change (u*s.val)*(g⁻¹*(γ*u)*s.val)⁻¹=γ⁻¹*g
      group
    · rintro ⟨w,hw,hw'⟩
      have hw'' : (g⁻¹*(γ*u)*s.val)⁻¹=w := by
        change (u*s.val)*w=γ⁻¹*g at hw'
        apply mul_left_cancel (a:=u*s.val)
        calc
          (u*s.val)*(g⁻¹*(γ*u)*s.val)⁻¹=γ⁻¹*g := by group
          _=(u*s.val)*w := hw'.symm
      simpa [←hw''] using hw
  simp [Set.indicator_apply,he]


section ExactIntegral
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (Γ : Subgroup G) [Countable Γ]
variable (μ : Measure G) [SMulInvariantMeasure G G μ]
variable {F : Set G} (hF : IsFundamentalDomain Γ F μ)
variable (r : X) (u : G) (W : Set G)
variable [Finite (stabilizer G r)] [Finite (stabilizer Γ (u • r))]

def normalizedOrbitMultiplicity (g : G) : ℝ≥0∞ :=
  (Nat.card (stabilizer G r):ℝ≥0∞)⁻¹ *
    ∑' x : orbit Γ (u • r), windowMultiplicity r x.val g W

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Countable Γ] in
theorem orbitMultiplicity_mul (g : G) :
    (Nat.card (stabilizer Γ (u • r)):ℝ≥0∞) *
      (∑' x : orbit Γ (u • r), windowMultiplicity r x.val g W) =
        ∑' s : stabilizer G r, ∑' γ : Γ,
          (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) ((γ:G)*g) := by
  rw [←orbit_tsum_eq (u • r) (fun x=>windowMultiplicity r x g W)]
  have he (γ : Γ) :
      windowMultiplicity r (γ • (u • r)) g W =
        ∑' s : stabilizer G r,(orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) ((γ:G)⁻¹*g) :=
    windowMultiplicity_translate r u g γ.val W
  simp_rw [he,ENNReal.tsum_comm (f:=fun γ : Γ=>fun s : stabilizer G r=> _)]
  apply tsum_congr
  intro s
  exact (Equiv.inv Γ).tsum_eq (fun γ : Γ=>(orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) ((γ:G)*g))

include hF in
theorem normalizedOrbitMultiplicity_integral (hW : MeasurableSet W) :
    (∫⁻ g in F, normalizedOrbitMultiplicity Γ r u W g ∂μ) =
      μ W⁻¹ / (Nat.card (stabilizer Γ (u • r)):ℝ≥0∞) := by
  let T := stabilizer G r
  let S := stabilizer Γ (u • r)
  let a : ℝ≥0∞ := Nat.card T
  let b : ℝ≥0∞ := Nat.card S
  have ha : a≠0 := by
    dsimp [a]
    exact_mod_cast Nat.card_pos (α:=T).ne'
  have hb : b≠0 := by
    dsimp [b]
    exact_mod_cast Nat.card_pos (α:=S).ne'
  have ha' : a≠⊤ := ENNReal.natCast_ne_top _
  have hb' : b≠⊤ := ENNReal.natCast_ne_top _
  let f (g : G) := ∑' x : orbit Γ (u • r), windowMultiplicity r x.val g W
  have hmul : (fun g=>b*f g) = fun g=>∑' s : T,∑' γ : Γ,
      (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) ((γ:G)*g) :=
    funext (orbitMultiplicity_mul Γ r u W)
  have hm : ∫⁻ g in F,b*f g ∂μ = a*μ W⁻¹ := by
    rw [hmul]
    have hmeas (s : T) : Measurable (fun g=>∑' γ : Γ,
          (orbitWindow r u W s).indicator (fun _=>(1:ℝ≥0∞)) ((γ:G)*g)) :=
      Measurable.tsum fun γ : Γ=> (measurable_const.indicator (hW.inv.const_smul (u*s.val))).comp (measurable_const_mul (γ:G))
    rw [lintegral_tsum (fun s : T=>(hmeas s).aemeasurable)]
    have he (s : T) : ∫⁻ g in F, (∑' γ : Γ,(orbitWindow r u W s).indicator
        (fun _=>(1:ℝ≥0∞)) ((γ:G)*g)) ∂μ = μ W⁻¹ := by
      rw [show (∫⁻ g in F, (∑' γ : Γ,(orbitWindow r u W s).indicator
        (fun _=>(1:ℝ≥0∞)) ((γ:G)*g)) ∂μ) =
        μ (orbitWindow r u W s) from fundamentalDomain_lintegral_window μ hF _ (hW.inv.const_smul _)]
      exact measure_smul μ _ _
    simp_rw [he]
    let : Fintype T := Fintype.ofFinite _
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card]
  change (∫⁻ g in F,a⁻¹*f g ∂μ)=μ W⁻¹/b
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ha)]
  rw [lintegral_const_mul' _ _ hb'] at hm
  have he : ∫⁻ g in F,f g ∂μ=b⁻¹*(a*μ W⁻¹) := by
    rw [←hm,←mul_assoc,ENNReal.inv_mul_cancel hb hb',one_mul]
  rw [he,div_eq_mul_inv]
  calc
    _ = (a⁻¹*a)*(μ W⁻¹*b⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel ha ha',one_mul]

end ExactIntegral

end SelmerRank
