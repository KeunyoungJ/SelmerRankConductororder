import SelmerRank.RankAssembly
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K]

def squares (K : Type) [Field K] : Subgroup Kˣ := (powMonoidHom 2).range

abbrev SquareClasses (K : Type) [Field K] := Kˣ ⧸ squares K

def squareClass : Kˣ →* SquareClasses K := QuotientGroup.mk' (squares K)

abbrev FiniteTwistGroup (K : Type) [Field K] :=
  {Γ : Subgroup (SquareClasses K) // Finite Γ}

def twistUnits (Γ : Subgroup (SquareClasses K)) : Subgroup Kˣ :=
  Γ.comap squareClass

theorem square_mem_twistUnits (Γ : Subgroup (SquareClasses K)) (u : Kˣ) :
    u^2 ∈ twistUnits Γ := by
  have hu : u^2 ∈ squares K := ⟨u, rfl⟩
  have he : squareClass (u^2) = 1 := (QuotientGroup.eq_one_iff _).2 hu
  change squareClass (u^2) ∈ Γ
  rw [he]
  exact Γ.one_mem

def restrictedScale (Γ : Subgroup (SquareClasses K)) : Setoid (Pair K) where
  r p q := ∃ d : Kˣ, d ∈ twistUnits Γ ∧
    q.val.1 = (d : K)^2*p.val.1 ∧ q.val.2 = (d : K)^3*p.val.2
  iseqv := by
    constructor
    · intro p
      exact ⟨1,(twistUnits Γ).one_mem,by simp,by simp⟩
    · rintro p q ⟨d,hd,h,k⟩
      refine ⟨d⁻¹,(twistUnits Γ).inv_mem hd,?_,?_⟩
      · rw [h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
      · rw [k,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
    · rintro p q r ⟨d,hd,h,k⟩ ⟨e,he,a,b⟩
      refine ⟨e*d,(twistUnits Γ).mul_mem he hd,?_,?_⟩
      · rw [a,h,Units.val_mul,mul_pow,mul_assoc]
      · rw [b,k,Units.val_mul,mul_pow,mul_assoc]

abbrev RestrictedOrbit (Γ : Subgroup (SquareClasses K)) := Quotient (restrictedScale Γ)

def restrictedOrbit (Γ : Subgroup (SquareClasses K)) : IsoClass K → RestrictedOrbit Γ :=
  Quotient.map id (by
    rintro p q ⟨u,h,k⟩
    exact ⟨u^2,square_mem_twistUnits Γ u,by simpa [← pow_mul] using h,
      by simpa [← pow_mul] using k⟩)

def forgetOrbit (Γ : Subgroup (SquareClasses K)) : RestrictedOrbit Γ → Orbit K :=
  Quotient.map id (by rintro p q ⟨d,_,h,k⟩; exact ⟨d,h,k⟩)

theorem forget_restrictedOrbit (Γ : Subgroup (SquareClasses K)) (E : IsoClass K) :
    forgetOrbit Γ (restrictedOrbit Γ E) = orbit E :=
  Quotient.inductionOn E fun _ => rfl

def restrictedRegular (Γ : Subgroup (SquareClasses K)) : RestrictedOrbit Γ → Bool :=
  Quotient.lift (fun p => decide (p.val.1 ≠ 0 ∧ p.val.2 ≠ 0)) (by
    rintro p q ⟨d,_,h,k⟩
    have hd : (d : K) ≠ 0 := Units.ne_zero d
    have he : (p.val.1 ≠ 0 ∧ p.val.2 ≠ 0) ↔ (q.val.1 ≠ 0 ∧ q.val.2 ≠ 0) := by
      simp [h,k,hd]
    by_cases hp : p.val.1 ≠ 0 ∧ p.val.2 ≠ 0
    · simp [hp,he.mp hp]
    · have hq : ¬ (q.val.1 ≠ 0 ∧ q.val.2 ≠ 0) := fun hq => hp (he.mpr hq)
      simp [hp,hq])

def twistPartition (Γ : Subgroup (SquareClasses K)) : TwistPartition K where
  Key := RestrictedOrbit Γ
  key := restrictedOrbit Γ
  full := forgetOrbit Γ
  respects := forget_restrictedOrbit Γ
  active := restrictedRegular Γ

theorem restrictedOrbit_eq_iff (Γ : Subgroup (SquareClasses K)) (p q : Pair K) :
    restrictedOrbit Γ (Quotient.mk (scale K 2) p) =
      restrictedOrbit Γ (Quotient.mk (scale K 2) q) ↔
      ∃ d : Kˣ, squareClass d ∈ Γ ∧ q.val.1 = (d : K)^2*p.val.1 ∧
        q.val.2 = (d : K)^3*p.val.2 := by
  change (Quotient.mk (restrictedScale Γ) p = Quotient.mk (restrictedScale Γ) q) ↔ _
  exact ⟨fun hh => Quotient.exact hh, fun hh => Quotient.sound (s := restrictedScale Γ) hh⟩

variable [NumberField K] (F : Family K) (h : FiniteCutoffs F)

def subgroupWeight (Γ : FiniteTwistGroup K) : ℝ → IsoClass K → ℝ :=
  partitionWeight F h (twistPartition Γ.val)

/-- Relative parity for any representative of a twist in the subgroup yields
the required parity identity on ambient isomorphism classes. -/
theorem relativeParity_of_twists (Γ : Subgroup (SquareClasses K)) (n : IsoClass K → ℕ)
    (hp : ∀ (p q : Pair K) (d : Kˣ), squareClass d ∈ Γ →
      p.val.1 ≠ 0 → p.val.2 ≠ 0 →
      q.val.1 = (d : K)^2*p.val.1 → q.val.2 = (d : K)^3*p.val.2 →
      (parity (n (Quotient.mk (scale K 2) p)) = parity (n (Quotient.mk (scale K 2) q)) ↔
        F.negative (Quotient.mk (scale K 2) p) = F.negative (Quotient.mk (scale K 2) q))) :
    RelativeParity F (twistPartition Γ) n := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      intro he ha
      obtain ⟨d,hd,hp1,hp2⟩ := (restrictedOrbit_eq_iff Γ p q).mp he
      change decide (p.val.1 ≠ 0 ∧ p.val.2 ≠ 0) = true at ha
      have hh := of_decide_eq_true ha
      exact hp p q d hd hh.1 hh.2 hp1 hp2

theorem absolute_relativeParity (Γ : Subgroup (SquareClasses K))
    (hp : ∀ E, F.negative E = decide (F.rank E % 2 = 1)) :
    RelativeParity F (twistPartition Γ) F.rank := by
  intro x y _ _
  rw [hp x,hp y]
  have hx : F.rank x % 2 = 0 ∨ F.rank x % 2 = 1 := by omega
  have hy : F.rank y % 2 = 0 ∨ F.rank y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [parity,hx,hy]

section AllFiniteSubgroups

variable (κ : FiniteTwistGroup K → ℝ)
variable (hg : MeanGoal F) (hne : Populated F h)
variable (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
variable (hb : ∀ Γ, Tendsto (weightAverage F h (subgroupWeight F h Γ)) atTop (𝓝 (κ Γ)))
variable (ht : ∀ Γ, Tendsto (weightedSelmer F h (subgroupWeight F h Γ) 5) atTop (𝓝 (6*κ Γ)))
variable (hpos : ∃ Γ, 0 < κ Γ)
variable (htail : ∀ ε : ℝ, 0 < ε → ∃ Γ, ∀ᶠ X in atTop,
    matched F h X ≤ weightAverage F h (subgroupWeight F h Γ) X + ε)

include hg hne hs hb ht hpos htail in
theorem rankGoal_of_subgroups
    (hp : ∀ E, F.negative E = decide (F.rank E % 2 = 1)) : RankGoal F :=
  rankGoal_of_partitions F h (fun Γ : FiniteTwistGroup K => twistPartition Γ.val) κ hne
    (meanGoal_five F h hg) hs hb ht hpos htail (fun Γ => absolute_relativeParity F Γ.val hp)

include hg hne hs hb ht hpos htail in
theorem rankWithoutShaGoal_of_subgroups
    (h2 : ∀ Γ, Tendsto (weightedSelmer F h (subgroupWeight F h Γ) 2) atTop (𝓝 (3*κ Γ)))
    (h4 : ∀ Γ, Tendsto (weightedSelmer F h (subgroupWeight F h Γ) 4) atTop (𝓝 (7*κ Γ)))
    (m2 u5 : IsoClass K → ℕ)
    (hm2 : ∀ E, F.rank E ≤ m2 E)
    (hD : ∀ E, (4 : ℝ)^(m2 E)-2^(m2 E) ≤ selmerSize F 4 E-selmerSize F 2 E)
    (hp2 : ∀ Γ : FiniteTwistGroup K, RelativeParity F (twistPartition Γ.val) m2)
    (hu5 : NumberField.IsTotallyReal K → ∀ E, F.rank E ≤ u5 E)
    (hs5 : NumberField.IsTotallyReal K → ∀ E, (5 : ℝ)^(u5 E) ≤ selmerSize F 5 E)
    (hp5 : NumberField.IsTotallyReal K → ∀ Γ : FiniteTwistGroup K,
      RelativeParity F (twistPartition Γ.val) u5) :
    RankWithoutShaGoal F :=
  rankWithoutShaGoal_of_partitions F h (fun Γ : FiniteTwistGroup K => twistPartition Γ.val) κ hne
    (meanGoal_five F h hg) hs hb ht hpos htail h2 h4 m2 u5 hm2 hD hp2 hu5 hs5 hp5

end AllFiniteSubgroups

end SelmerRank
