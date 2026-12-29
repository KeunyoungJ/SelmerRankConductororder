import SelmerRank.HigherRayModulus
import SelmerRank.HigherHilbertSigns

/-! The index bound for a quotient with the archimedean signs restored. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Subgroup SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open CubicIdealSeries
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (R : Finset (FinitePrime K)) (m : R → ℕ)
variable {A C D H : Type} [CommGroup C] [CommGroup A] [CommGroup D] [CommGroup H]
    (f : A →* D) (n : C →* D) (s : A →* H)

abbrev SignedNormQuotient := (D × H) ⧸ signedNorms f n s

theorem signed_norms_exponent (he : ∀ x : D, x^2 ∈ n.range) (hh : ∀ x : H, x^2 = 1)
    (x : SignedNormQuotient f n s) : x^2 = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [←map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨b,hb⟩ := he x.1
  exact (signed_norms_mem f n s _).mpr ⟨1,b,Prod.ext (by rw [map_one,one_mul]; exact hb.symm)
    (by rw [map_one s]; exact hh x.2)⟩

theorem signed_norms_upper (hBW : BarroeroWidmerInput) (hd : Module.finrank K L = 2)
    (hm : ∀ v, 0 < m v)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (h₂ : ∀ x : D, x^2 ∈ n.range) (hh : ∀ x : H, x^2 = 1)
    (g : rayIdeals R →* D × H)
    (hg : rayPrincipal R (rayModulus R m) ≤ (signedNorms f n s).comap g)
    (hgen : ∀ p : D × H, ∃ x : rayIdeals R, p/g x ∈ signedNorms f n s)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 2 → ∀ h : Away R (prime v),
      g (rayIntegral R (prime v) h) ∈ signedNorms f n s) :
    (signedNorms f n s).index ≤ 2 := by
  let U := SignedNormQuotient f n s
  let q : D × H →* U := QuotientGroup.mk' _
  let u : SignedRay R (rayModulus R m) →* U := QuotientGroup.lift _ (q.comp g)
    (fun x hx => (QuotientGroup.eq_one_iff _).mpr (hg hx))
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨x,hx⟩ := hgen p
    exact ⟨QuotientGroup.mk' _ x, (QuotientGroup.eq_iff_div_mem.mpr hx).symm⟩
  let : Finite (SignedRay R (rayModulus R m)) := signed_finite R _ (ray_modulus_coprime R m hm)
  let : Finite U := Finite.of_surjective _ hu
  let : Fintype U := Fintype.ofFinite _
  rw [index, Nat.card_eq_fintype_card]
  apply signed_index_bound R m hBW hd hm u hu (signed_norms_exponent f n s h₂ hh) _ he
  intro v hv hv'
  have h : Away R (prime v) := by simpa using (away_prime_mul hv 1).mpr (away_one R)
  rw [signed_label_eq R _ _ h]
  exact (QuotientGroup.eq_one_iff _).mpr (hsplit v hv hv' h)

end SelmerRank.HigherRecord

