import SelmerRank.CurveClasses

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical Topology

namespace SelmerRank

variable {K : Type} [Field K]

def twistPair (d : Kˣ) (p : Pair K) : Pair K :=
  ⟨((d : K)^2*p.val.1,(d : K)^3*p.val.2),by
    have he : 4*((d : K)^2*p.val.1)^3+27*((d : K)^3*p.val.2)^2 =
      (d : K)^6*(4*p.val.1^3+27*p.val.2^2) := by ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ d.ne_zero) p.property⟩

def twistByUnit (d : Kˣ) : IsoClass K → IsoClass K :=
  Quotient.map (twistPair d) (by
    rintro p q ⟨u,h4,h6⟩
    refine ⟨u,?_ ,?_⟩
    · change (d : K)^2*q.val.1 = (u : K)^4*((d : K)^2*p.val.1)
      rw [h4]
      ring
    · change (d : K)^3*q.val.2 = (u : K)^6*((d : K)^3*p.val.2)
      rw [h6]
      ring)

theorem twistByUnit_eq_of_squareClass {d e : Kˣ} (h : squareClass d = squareClass e) :
    twistByUnit d = twistByUnit e := by
  obtain ⟨z,hz,hde⟩ := (QuotientGroup.mk'_eq_mk' (N := squares K)).mp h
  obtain ⟨u,hu⟩ := hz
  change u^2 = z at hu
  rw [← hu] at hde
  funext x
  induction x using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    refine ⟨u,?_ ,?_⟩
    · change (e : K)^2*p.val.1 = (u : K)^4*((d : K)^2*p.val.1)
      rw [← hde,Units.val_mul,Units.val_pow_eq_pow_val]
      ring
    · change (e : K)^3*p.val.2 = (u : K)^6*((d : K)^3*p.val.2)
      rw [← hde,Units.val_mul,Units.val_pow_eq_pow_val]
      ring

/-- Quadratic twisting is defined on squareclasses and on isomorphism classes. -/
def twist : SquareClasses K → IsoClass K → IsoClass K :=
  Quotient.lift twistByUnit (by
    intro d e h
    exact twistByUnit_eq_of_squareClass (Quotient.sound h))

theorem twist_mk (d : Kˣ) (E : IsoClass K) :
    twist (squareClass d) E = twistByUnit d E := rfl

theorem twist_pair_mk (d : Kˣ) (p : Pair K) :
    twist (squareClass d) (Quotient.mk (scale K 2) p) =
      Quotient.mk (scale K 2) (twistPair d p) := rfl

theorem twist_one (E : IsoClass K) : twist 1 E = E := by
  induction E using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk (scale K 2) (twistPair 1 p) = _
    apply Quotient.sound
    refine ⟨1,?_ ,?_⟩ <;> simp [twistPair]

theorem twist_mul (a b : SquareClasses K) (E : IsoClass K) :
    twist (a*b) E = twist a (twist b E) := by
  obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (squares K) a
  obtain ⟨e,rfl⟩ := QuotientGroup.mk'_surjective (squares K) b
  induction E using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk (scale K 2) (twistPair (d*e) p) =
      Quotient.mk (scale K 2) (twistPair d (twistPair e p))
    congr 1
    apply Subtype.ext
    apply Prod.ext <;> simp [twistPair,mul_pow,mul_assoc]

/-- Each restricted orbit is exactly the image of the subgroup's twists.
No assumption that the conductor sample is invariant under twists is used. -/
theorem restrictedOrbit_iff_twist (Γ : Subgroup (SquareClasses K)) (E E' : IsoClass K) :
    restrictedOrbit Γ E = restrictedOrbit Γ E' ↔ ∃ d : Γ, twist d.val E = E' := by
  induction E using Quotient.inductionOn with
  | _ p =>
    induction E' using Quotient.inductionOn with
    | _ q =>
      constructor
      · intro h
        obtain ⟨d,hd,h4,h6⟩ := (restrictedOrbit_eq_iff Γ p q).mp h
        refine ⟨⟨squareClass d,hd⟩,?_⟩
        rw [twist_pair_mk]
        congr 1
        apply Subtype.ext
        exact Prod.ext h4.symm h6.symm
      · rintro ⟨d,hd⟩
        obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (squares K) d.val
        have hu' : squareClass u = d.val := hu
        rw [← hu',twist_pair_mk] at hd
        obtain ⟨a,h4,h6⟩ : (scale K 2).r (twistPair u p) q := Quotient.exact hd
        apply (restrictedOrbit_eq_iff Γ p q).mpr
        refine ⟨u*a^2,?_ ,?_ ,?_⟩
        · rw [map_mul]
          have ha : squareClass (a^2) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨a,rfl⟩
          rw [ha,hu']
          exact Γ.mul_mem d.property Γ.one_mem
        · rw [h4]
          simp only [twistPair,Units.val_mul,Units.val_pow_eq_pow_val]
          ring
        · rw [h6]
          simp only [twistPair,Units.val_mul,Units.val_pow_eq_pow_val]
          ring

theorem restrictedOrbit_finite (Γ : FiniteTwistGroup K) (E : IsoClass K) :
    {E' : IsoClass K | restrictedOrbit Γ.val E = restrictedOrbit Γ.val E'}.Finite := by
  let := Γ.property
  have hEq : {E' : IsoClass K | restrictedOrbit Γ.val E = restrictedOrbit Γ.val E'} =
      Set.range (fun d : Γ.val => twist d.val E) := by
    ext E'
    exact (restrictedOrbit_iff_twist Γ.val E E')
  rw [hEq]
  exact Set.finite_range _

/-- Off the two exceptional axes, only the trivial squareclass fixes a curve. -/
theorem twist_free_of_pair (d : SquareClasses K) (p : Pair K)
    (hA : p.val.1 ≠ 0) (hB : p.val.2 ≠ 0)
    (h : twist d (Quotient.mk (scale K 2) p) = Quotient.mk (scale K 2) p) : d = 1 := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (squares K) d
  have hu' : squareClass u = d := hu
  rw [← hu',twist_pair_mk] at h
  obtain ⟨v,h4,h6⟩ : (scale K 2).r p (twistPair u p) := Quotient.exact h.symm
  have h2 : (u : K)^2 = (v : K)^4 := mul_right_cancel₀ hA h4
  have h3 : (u : K)^3 = (v : K)^6 := mul_right_cancel₀ hB h6
  have he : (u : K) = (v : K)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 v.ne_zero)
    calc
      (u : K)*(v : K)^4 = (u : K)*(u : K)^2 := by rw [h2]
      _ = (u : K)^3 := by ring
      _ = (v : K)^6 := h3
      _ = (v : K)^2*(v : K)^4 := by ring
  have huv : u = v^2 := Units.ext he
  rw [← hu',huv]
  exact (QuotientGroup.eq_one_iff _).2 ⟨v,rfl⟩

theorem finiteOrbit_card_le (Γ : FiniteTwistGroup K) (E : IsoClass K) :
    ({E' : IsoClass K | restrictedOrbit Γ.val E = restrictedOrbit Γ.val E'}).ncard ≤
      Nat.card Γ.val := by
  let := Γ.property
  have hEq : {E' : IsoClass K | restrictedOrbit Γ.val E = restrictedOrbit Γ.val E'} =
      Set.range (fun d : Γ.val => twist d.val E) := by
    ext E'
    exact restrictedOrbit_iff_twist Γ.val E E'
  rw [hEq,← Set.image_univ,← Set.ncard_univ]
  exact Set.ncard_image_le

variable [NumberField K] (F : Family K) (h : FiniteCutoffs F)

theorem subgroup_signCount_le (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K) (s : Bool) :
    signCount (sample F h X) (restrictedOrbit Γ.val) F.negative (restrictedOrbit Γ.val E) s ≤
      Nat.card Γ.val := by
  refine le_trans ?_ (finiteOrbit_card_le Γ E)
  unfold signCount
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (restrictedOrbit_finite Γ E)
  intro E' hE'
  simp only [signFiber,fiber,Finset.mem_coe,Finset.mem_filter] at hE'
  exact hE'.1.2.symm

/-- On a sampled regular curve admitting an opposite-sign sampled twist,
the matching weight is at least the inverse subgroup order. -/
theorem subgroupWeight_pos_bound (Γ : FiniteTwistGroup K) (X : ℝ)
    (E E' : IsoClass K) (hE : E ∈ sample F h X) (hE' : E' ∈ sample F h X)
    (hOrb : restrictedOrbit Γ.val E = restrictedOrbit Γ.val E')
    (hreg : regularClass E = true) (hs : F.negative E ≠ F.negative E') :
    1 / (Nat.card Γ.val : ℝ) ≤ subgroupWeight F h Γ X E := by
  let j := restrictedOrbit Γ.val E
  have hactive : restrictedRegular Γ.val j = true := by
    induction E using Quotient.inductionOn with
    | _ p =>
      exact hreg
  let N := signCount (sample F h X) (restrictedOrbit Γ.val) F.negative j
  have hpos (s : Bool) : 0 < N s := by
    apply Finset.card_pos.mpr
    by_cases hb : F.negative E = s
    · refine ⟨E,?_⟩
      simp [signFiber,fiber,j,hE,hb]
    · have hb' : F.negative E' = s := by
        cases h1 : F.negative E <;> cases h2 : F.negative E' <;> cases s <;> simp_all
      refine ⟨E',?_⟩
      simp [signFiber,fiber,j,hE',← hOrb,hb']
  have hN : N (F.negative E) ≤ Nat.card Γ.val := subgroup_signCount_le F h Γ X E _
  have hM : 1 ≤ matchedCount (sample F h X) (restrictedOrbit Γ.val) F.negative j :=
    le_min (hpos false) (hpos true)
  change 1 / (Nat.card Γ.val : ℝ) ≤
    if restrictedRegular Γ.val j then
      (matchedCount (sample F h X) (restrictedOrbit Γ.val) F.negative j : ℝ) / N (F.negative E)
    else 0
  rw [ite_eq_left hactive]
  exact div_le_div₀ (by norm_num) (by exact_mod_cast hM)
    (by exact_mod_cast hpos (F.negative E)) (by exact_mod_cast hN)

/-- A single specified quadratic twist with opposite root number suffices
for a positive contribution to the matched mass. -/
def oppositeTwistEvent (Γ : FiniteTwistGroup K) (d : Γ.val) (X : ℝ) (E : IsoClass K) : Prop :=
  regularClass E = true ∧ twist d.val E ∈ sample F h X ∧
    F.negative E ≠ F.negative (twist d.val E)

theorem positive_mass_of_opposite_event (Γ : FiniteTwistGroup K) (d : Γ.val)
    (κ p : ℝ) (hp : 0 < p)
    (hlim : Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 κ))
    (hEvent : Tendsto (weightAverage F h
      (fun X E => ind (oppositeTwistEvent F h Γ d X E))) atTop (𝓝 p)) : 0 < κ := by
  let := Γ.property
  have hG : 0 < (Nat.card Γ.val : ℝ) := by exact_mod_cast Nat.card_pos
  have hbound (X : ℝ) : weightAverage F h (fun X E => ind (oppositeTwistEvent F h Γ d X E)) X /
      Nat.card Γ.val ≤ weightAverage F h (subgroupWeight F h Γ) X := by
    change mean (sample F h X) (fun E => ind (oppositeTwistEvent F h Γ d X E)) /
      Nat.card Γ.val ≤ mean (sample F h X) (subgroupWeight F h Γ X)
    rw [← mean_div]
    apply mean_mono
    intro E hE
    by_cases he : oppositeTwistEvent F h Γ d X E
    · simp only [ind,he,ite_true]
      exact subgroupWeight_pos_bound F h Γ X E (twist d.val E) hE he.2.1
        ((restrictedOrbit_iff_twist Γ.val _ _).mpr ⟨d,rfl⟩) he.1 he.2.2
    · simp only [ind,he,ite_false,zero_div]
      exact (partitionWeight_bounds F h (twistPartition Γ.val) X E).1
  have hle := le_of_tendsto_of_tendsto (hEvent.div_const (Nat.card Γ.val : ℝ)) hlim
    (Eventually.of_forall hbound)
  exact (div_pos hp hG).trans_le hle

/-- Failure of a finite subgroup to contain all sampled twists of a regular
curve, together with the omitted exceptional axes. -/
def outsideSubgroupEvent (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K) : Prop :=
  regularClass E = false ∨ ∃ E' ∈ sample F h X, orbit E = orbit E' ∧
    restrictedOrbit Γ.val E ≠ restrictedOrbit Γ.val E'

theorem full_weight_eq_subgroup_of_good (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K)
    (hg : ¬ outsideSubgroupEvent F h Γ X E) :
    matchingWeight (sample F h X) orbit F.negative (fun _ => true) E = subgroupWeight F h Γ X E := by
  have hreg : regularClass E = true := Bool.eq_true_of_not_eq_false (fun h => hg (.inl h))
  have hactive : restrictedRegular Γ.val (restrictedOrbit Γ.val E) = true := by
    induction E using Quotient.inductionOn with
    | _ p => exact hreg
  have heq (b : Bool) : signFiber (sample F h X) orbit F.negative (orbit E) b =
      signFiber (sample F h X) (restrictedOrbit Γ.val) F.negative (restrictedOrbit Γ.val E) b := by
    ext E'
    simp only [signFiber,fiber,Finset.mem_filter]
    constructor
    · intro hh
      refine ⟨⟨hh.1.1,?_⟩,hh.2⟩
      by_contra hn
      exact hg (.inr ⟨E',hh.1.1,hh.1.2.symm,Ne.symm hn⟩)
    · intro hh
      exact ⟨⟨hh.1.1,by simpa [forget_restrictedOrbit] using congrArg (forgetOrbit Γ.val) hh.1.2⟩,hh.2⟩
  unfold subgroupWeight partitionWeight twistPartition matchingWeight matchedCount signCount
  simp only [hactive,ite_true,heq]

theorem matched_le_subgroup_add_bad (Γ : FiniteTwistGroup K) (X : ℝ) :
    matched F h X ≤ weightAverage F h (subgroupWeight F h Γ) X +
      weightAverage F h (fun X E => ind (outsideSubgroupEvent F h Γ X E)) X := by
  rw [← full_weight_eq_matched F h X]
  change mean (sample F h X) (matchingWeight (sample F h X) orbit F.negative (fun _ => true)) ≤
    mean (sample F h X) (subgroupWeight F h Γ X) +
      mean (sample F h X) (fun E => ind (outsideSubgroupEvent F h Γ X E))
  rw [← mean_add]
  apply mean_mono
  intro E _
  by_cases hbad : outsideSubgroupEvent F h Γ X E
  · have hW := (matchingWeight_bounds (sample F h X) orbit F.negative (fun _ => true) E).2
    have hw := (partitionWeight_bounds F h (twistPartition Γ.val) X E).1
    simp only [ind,hbad,ite_true]
    change _ ≤ partitionWeight F h (twistPartition Γ.val) X E + 1
    linarith
  · rw [full_weight_eq_subgroup_of_good F h Γ X E hbad]
    simp [ind,hbad]

end SelmerRank
