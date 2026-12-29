import SelmerRank.UnitRegion

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def torsionNeg (u : Units.torsion K) : Units.torsion K :=
  ⟨-u.val,by
    rw [Units.mem_torsion]
    intro v
    have h := ((Units.mem_torsion K).mp u.property) v
    change v (-(u.val:K)) = 1
    change v.val (-(u.val:K)) = 1
    rw [v.val.map_neg]
    exact h⟩

theorem torsionNeg_ne (u : Units.torsion K) : torsionNeg u ≠ u := by
  intro h
  have hh := congrArg (fun t : Units.torsion K => (t.val:K)) h
  change -(u.val:K) = (u.val:K) at hh
  have hz : (u.val:K) = 0 := by linear_combination -hh / 2
  exact Units.coe_ne_zero _ hz

omit [NumberField K] in
theorem unitScale_eq_iff (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (u v : (𝓞 K)ˣ) :
    unitScale u p = unitScale v p ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have h4 := congrArg (fun q : Pair K => q.val.1) h
    have h6 := congrArg (fun q : Pair K => q.val.2) h
    change ((u:K)^2)^2*p.val.1 = ((v:K)^2)^2*p.val.1 at h4
    change ((u:K)^2)^3*p.val.2 = ((v:K)^2)^3*p.val.2 at h6
    have h₄ := mul_right_cancel₀ ha h4
    have h₆ := mul_right_cancel₀ hb h6
    have hsq : (u:K)^2 = (v:K)^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 (Units.coe_ne_zero u)))
      calc
        _ = ((u:K)^2)^3 := by ring
        _ = ((v:K)^2)^3 := h₆
        _ = ((v:K)^2)^2*(v:K)^2 := by ring
        _ = _ := by rw [← h₄]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · left
      exact Units.ext (RingOfIntegers.coe_injective h)
    · right
      apply Units.ext
      apply RingOfIntegers.coe_injective
      exact h
  · rintro (rfl|h)
    · rfl
    · subst u
      apply Subtype.ext
      apply Prod.ext
      · change ((-(v:K))^2)^2*p.val.1 = ((v:K)^2)^2*p.val.1
        ring
      · change ((-(v:K))^2)^3*p.val.2 = ((v:K)^2)^3*p.val.2
        ring

theorem unitScale_torsion_region (p : Pair K) (hp : inUnitRegion p)
    (u : Units.torsion K) : inUnitRegion (unitScale u.val p) := by
  unfold inUnitRegion
  rw [unitLogCoordinate_scale,(NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mpr u.property,add_zero]
  exact hp

local instance : Fintype (Units.torsion K) := Fintype.ofFinite _

def torsionPairs (p : Pair K) : Finset (Pair K) :=
  Finset.univ.image (fun u : Units.torsion K => unitScale u.val p)

theorem torsionPairs_card (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0) :
    2 * (torsionPairs p).card = Units.torsionOrder K := by
  classical
  let f := fun u : Units.torsion K => unitScale u.val p
  have hcard (q : Pair K) (hq : q ∈ torsionPairs p) :
      (Finset.univ.filter fun u : Units.torsion K => f u = q).card = 2 := by
    unfold torsionPairs at hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
    change (Finset.univ.filter fun v : Units.torsion K => f v = f u).card = 2
    have he : (Finset.univ.filter fun v : Units.torsion K => f v = f u) =
        {u,torsionNeg u} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
        f,unitScale_eq_iff p ha hb]
      constructor
      · rintro (hv|hv)
        · exact Or.inl (Subtype.ext hv)
        · exact Or.inr (Subtype.ext hv)
      · rintro (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [he,Finset.card_pair (Ne.symm (torsionNeg_ne u))]
  have ht := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Units.torsion K)))
    (t := torsionPairs p) (f := f) (fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  rw [Finset.sum_congr rfl hcard,Finset.sum_const,nsmul_eq_mul,mul_comm] at ht
  rw [Units.torsionOrder,Nat.card_eq_fintype_card,Fintype.card,ht]
  rfl

/-- Exactly the representatives in the unit region with the
prescribed content, including possible excess content. -/
theorem torsionPairs_spec (p : Pair K) (hp : inUnitRegion p) (q : Pair K) :
    q ∈ torsionPairs p ↔ (scale K 2).r p q ∧ contentIdeal p = contentIdeal q ∧ inUnitRegion q := by
  constructor
  · intro h
    unfold torsionPairs at h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Quotient.exact (unitScale_class u.val p).symm,
      (unitScale_content u.val p).symm,unitScale_torsion_region p hp u⟩
  · rintro ⟨h,hc,hq⟩
    obtain ⟨u,hu⟩ := unitRegion_same_content p q h hc hp hq
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu.symm⟩

end SelmerRank
