import SelmerRank.CubicChartInvariants
import SelmerRank.SectionPolynomialIdentity

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cubicSection_invariant_values {R : Type} [CommRing R] (A B : R) :
    ternaryCubicExplicitInvariantPair.evalA (cubicWeierstrassCoordinates A B)=1296*A ∧
      ternaryCubicExplicitInvariantPair.evalB (cubicWeierstrassCoordinates A B)=46656*B := by
  rw [(ternaryCubicExplicitInvariant_eval _).1,(ternaryCubicExplicitInvariant_eval _).2]
  have he : cubicWeierstrassCoordinates A B=fun i=>(-1:R)*ternaryCubicWeierstrass A B i := by
    funext i
    fin_cases i <;> simp [cubicWeierstrassCoordinates,ternaryCubicWeierstrass]
  rw [he,ternaryCubic_c4_scale,ternaryCubic_c6_scale,ternaryCubic_c4_section,ternaryCubic_c6_section]
  constructor <;> ring

/-- Actual invariant section charts detect bounded-degree polynomial
identities uniformly over large finite fields. -/
theorem cubicSection_identity (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v) (d : ℕ) :
    ∃ N : ℕ,∀ {k : Type} [Field k] [Fintype k],
      (2:k)≠0→(3:k)≠0→(1296:k)≠0→(46656:k)≠0→N<Fintype.card k→
      ∀ P : MvPolynomial (Fin 10) k,P.totalDegree≤d →
      (∀ A B : k,∀ t : Fin 8→k,
        eval (fun i=>eval t (cubicSLChart (cubicWeierstrassCoordinates A B) i)) P=0)→P=0 := by
  obtain ⟨M,D,h⟩ := cubicSLChart_weierstrass_image_bound
  refine ⟨max (2*D) (2*M*d),?_⟩
  intro k _ _ hu ht hA hB hq P hd hp
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  let f (z : k×k) (t : Fin 8→k) := fun i : Fin 10=>eval t (cubicSLChart (cubicWeierstrassCoordinates z.1 z.2) i)
  let I (x : Fin 10→k) := (ternaryCubicExplicitInvariantPair.evalA x/1296,
    ternaryCubicExplicitInvariantPair.evalB x/46656)
  have hI (z : k×k) (t : Fin 8→k) : I (f z t)=z := by
    have he := cubicSLChart_invariant v hInv (cubicWeierstrassCoordinates z.1 z.2) t
    have hv := cubicSection_invariant_values z.1 z.2
    apply Prod.ext
    · change ternaryCubicExplicitInvariantPair.evalA (f z t)/1296=z.1
      rw [he.1,hv.1,mul_comm,mul_div_cancel_right₀ _ hA]
    · change ternaryCubicExplicitInvariantPair.evalB (f z t)/46656=z.2
      rw [he.2,hv.2,mul_comm,mul_div_cancel_right₀ _ hB]
  let U := Finset.univ.biUnion (fun z=>Finset.univ.image (f z))
  have hU : Fintype.card k^10≤2*M*U.card :=
    SectionTest.packing f I hI (2*M) (fun z=>h z.1 z.2 hu ht hq₁)
  apply SectionTest.identity_of_card U P (2*M) hU
    (lt_of_le_of_lt (Nat.mul_le_mul_left (2*M) hd) hq₂)
  intro x hx
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
  exact hp z.1 z.2 t

end SelmerRank
