import SelmerRank.HigherPfaffianUnitPivot
import SelmerRank.HigherPfaffianIntegralOrbit

/-! An integral proper transporter to a short section defined over the original local ring. Only two and three need to be units. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

theorem unit_short_section [CharZero F] {R : Type} [CommRing R] (f : R →+* F) (x : Fin 50 → R)
    (h₂ : IsUnit (2:R)) (h₃ : IsUnit (3:R))
    (a b : F) (g h : M) (hd : g.det * h.det^2 = 1)
    (he : pfaffianVectorTransform (f ∘ x) g h = SectionKernel.pfaffianSection a b) :
    ∃ c d : R, f c = a ∧ f d = b := by
  obtain ⟨u,v,Δ,hu,hv,_,_⟩ := trace_integral_invariants
  have h₄ := trace_normalized_relative u 4 (by decide) 85120 (by decide) hu (f ∘ x) g h (hd.trans_ne one_ne_zero)
  have h₆ := trace_normalized_relative v 6 (by decide) 13132800 (by decide) hv (f ∘ x) g h (hd.trans_ne one_ne_zero)
  rw [he,hd,one_pow,one_mul,show f ∘ x = fun i => f (x i) from rfl,←pfaffianInvariantEval_map u f x,(trace_normalized_section u v hu hv a b).1] at h₄
  rw [he,hd,one_pow,one_mul,show f ∘ x = fun i => f (x i) from rfl,←pfaffianInvariantEval_map v f x,(trace_normalized_section u v hu hv a b).2] at h₆
  have h48 : IsUnit (-48:R) := by
    rw [show (-48:R) = -(2^4 * 3) by norm_num]
    exact ((h₂.pow _).mul h₃).neg
  have h864 : IsUnit (-864:R) := by
    rw [show (-864:R) = -(2^5 * 3^3) by norm_num]
    exact ((h₂.pow _).mul (h₃.pow _)).neg
  obtain ⟨c,hc⟩ := show (-48:R) ∣ pfaffianInvariantEval u x from h48.dvd
  obtain ⟨d,hb⟩ := show (-864:R) ∣ pfaffianInvariantEval v x from h864.dvd
  rw [hc,map_mul,map_neg,map_ofNat] at h₄
  rw [hb,map_mul,map_neg,map_ofNat] at h₆
  exact ⟨c,d,mul_left_cancel₀ (by norm_num) h₄.symm,mul_left_cancel₀ (by norm_num) h₆.symm⟩


theorem unit_integral_orbit [CharZero F] [IsAlgClosed F] {R : Type} [CommRing R]
    (A : ValuationSubring F) (j : R →+* A) (x : Fin 50 → R)
    (h₂ : IsUnit (2:R)) (h₃ : IsUnit (3:R)) (hx : IsUnit (pfaffianDiscriminant x)) :
    ∃ (a b : R) (G H : Matrix N N A), G.det * H.det^2 = 1 ∧
      pfaffianActionMatrix G H *ᵥ (j ∘ x) = SectionKernel.pfaffianSection (j a) (j b) := by
  let f := (algebraMap A F).comp j
  have hd : pfaffianDiscriminant (f ∘ x) ≠ 0 := by
    rw [show f ∘ x = fun i => f (x i) from rfl,←pfaffianDiscriminant_map]
    exact (hx.map f).ne_zero
  obtain ⟨a,b,g,h,hχ,he⟩ := trace_proper_orbit _ hd
  obtain ⟨c,d,hc,hb⟩ := unit_short_section f x h₂ h₃ a b g h hχ he
  have hu : IsUnit (pfaffianDiscriminant (j ∘ x)) := by
    rw [show j ∘ x = fun i => j (x i) from rfl,←pfaffianDiscriminant_map]
    exact hx.map j
  have hv : pfaffianVectorTransform (algebraMap A F ∘ (j ∘ x)) g h =
      algebraMap A F ∘ SectionKernel.pfaffianSection (j c) (j d) := by
    rw [show algebraMap A F ∘ (j ∘ x) = f ∘ x from rfl, he,
      show algebraMap A F ∘ SectionKernel.pfaffianSection (j c) (j d) = _ from
        pfaffianSection_map (algebraMap A F) (j c) (j d)]
    exact congrArg₂ SectionKernel.pfaffianSection hc.symm hb.symm
  obtain ⟨G,H,hG,hH⟩ := trace_integral_transporter A _ _ hu g h hχ hv
  exact ⟨c,d,G,H,hG,hH⟩

end SelmerRank.HigherRecord
