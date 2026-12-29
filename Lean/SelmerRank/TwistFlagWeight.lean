import SelmerRank.LocalRecord

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem twist_injective_regular (E : IsoClass K) (hreg : regularClass E = true) :
    Function.Injective (fun d : SquareClasses K => twist d E) := by
  intro d e he
  change twist d E = twist e E at he
  have hh : twist (e⁻¹*d) E = E := by
    rw [twist_mul,he,← twist_mul,inv_mul_cancel,twist_one]
  have hpair := (regularClass_out E).mp hreg
  have he' : twist (e⁻¹*d) (Quotient.mk (scale K 2) E.out) = Quotient.mk (scale K 2) E.out := by
    rw [Quotient.out_eq E]
    exact hh
  have hfree := twist_free_of_pair (e⁻¹*d) E.out hpair.1 hpair.2 he'
  exact (inv_mul_eq_one.mp hfree).symm

variable (F : Family K) (h : FiniteCutoffs F)

def twistFlags (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K) :
    Γ.val → Bool × Bool :=
  fun d => (decide (twist d.val E ∈ sample F h X),
    decide (F.negative (twist d.val E) ≠ F.negative E))

def flagCount (Γ : FiniteTwistGroup K) (a : Γ.val → Bool × Bool) (b : Bool) : ℕ :=
  letI := Γ.property
  letI := Fintype.ofFinite Γ.val
  (Finset.univ.filter (fun d => a d = (true,b))).card

def flagWeight (Γ : FiniteTwistGroup K) (a : Γ.val → Bool × Bool) : ℝ :=
  (min (flagCount Γ a false) (flagCount Γ a true) : ℝ)/flagCount Γ a false

theorem signCount_twistFlags (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K)
    (hreg : regularClass E = true) (b : Bool) :
    signCount (sample F h X) (restrictedOrbit Γ.val) F.negative (restrictedOrbit Γ.val E)
      (if b then !F.negative E else F.negative E) =
      flagCount Γ (twistFlags F h Γ X E) b := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  let im : Γ.val ↪ IsoClass K :=
    ⟨fun d => twist d.val E,fun a b he => Subtype.ext ((twist_injective_regular E hreg) he)⟩
  let D := Finset.univ.filter (fun d : Γ.val => twistFlags F h Γ X E d = (true,b))
  have he : signFiber (sample F h X) (restrictedOrbit Γ.val) F.negative (restrictedOrbit Γ.val E)
      (if b then !F.negative E else F.negative E) = D.map im := by
    ext E'
    simp only [signFiber,fiber,Finset.mem_filter,Finset.mem_map,D,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨hs,ho⟩,hb⟩
      obtain ⟨d,hd⟩ := (restrictedOrbit_iff_twist Γ.val E E').mp ho.symm
      refine ⟨d,?_,hd⟩
      rw [← hd] at hs hb
      cases hE : F.negative E <;> cases b <;> simp_all [twistFlags]
    · rintro ⟨d,hd,he⟩
      change twist d.val E = E' at he
      subst E'
      have ho : restrictedOrbit Γ.val E = restrictedOrbit Γ.val (twist d.val E) :=
        (restrictedOrbit_iff_twist Γ.val E _).mpr ⟨d,rfl⟩
      refine ⟨⟨?_,ho.symm⟩,?_⟩
      · simpa [twistFlags] using congrArg Prod.fst hd
      · cases hE : F.negative E <;> cases b <;>
          simp_all [twistFlags]
  rw [signCount,he,Finset.card_map]
  rfl

theorem subgroupWeight_eq_flags (Γ : FiniteTwistGroup K) (X : ℝ) (E : IsoClass K) :
    subgroupWeight F h Γ X E = if regularClass E then flagWeight Γ (twistFlags F h Γ X E) else 0 := by
  by_cases hr : regularClass E = true
  · have hactive : restrictedRegular Γ.val (restrictedOrbit Γ.val E) = true := by
      induction E using Quotient.inductionOn with
      | _ p => exact hr
    have h₀ := signCount_twistFlags F h Γ X E hr false
    have h₁ := signCount_twistFlags F h Γ X E hr true
    unfold subgroupWeight partitionWeight matchingWeight
    change (if restrictedRegular Γ.val (restrictedOrbit Γ.val E) then _ else 0) = _
    rw [hactive,hr]
    simp only [ite_true]
    unfold flagWeight matchedCount
    cases hb : F.negative E <;> simp_all [twistPartition]
    rw [min_comm]
  · have hactive : restrictedRegular Γ.val (restrictedOrbit Γ.val E) = false := by
      have hh : regularClass E = false := by cases h : regularClass E <;> simp_all
      induction E using Quotient.inductionOn with
      | _ p => exact hh
    unfold subgroupWeight partitionWeight matchingWeight
    change (if restrictedRegular Γ.val (restrictedOrbit Γ.val E) then _ else 0) = _
    simp [hactive,hr]

end SelmerRank
