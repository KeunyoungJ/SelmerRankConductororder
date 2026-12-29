import SelmerRank.NormalizedFiberStabilizers

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank

open NumberField
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

theorem smoothAdmissibleCubicCosets_uniform (v₀ : FinitePrime K)
    (hInv : ∀ v : FinitePrime K,FisherCubicDiscriminantInvariant v) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (2:LocalResidue w)≠0→(3:LocalResidue w)≠0→(1296:LocalResidue w)≠0→(46656:LocalResidue w)≠0→
      N<Nat.card (LocalResidue w) →
      ∀ (f : TernaryCubic (LocalField w)),f.IsLocalIntegral w→f.discriminant w≠0→
      Finite (smoothAdmissibleCubicCosets w f) ∧ Nat.card (smoothAdmissibleCubicCosets w f)≤C := by
  obtain ⟨C,N,hCN⟩ := smoothAdmissibleCubicCosets_card v₀ hInv
  obtain ⟨N',hN⟩ := cubic_smoothArrival_minor v₀ (hInv v₀)
  obtain ⟨M,hM⟩ := NormalizedFiber.cubic_stabilizer_list
  refine ⟨C*M,max N N',?_⟩
  intro w h₂ h₃ hA hB hq f hf hd
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  by_cases h : (smoothAdmissibleCubicCosets w f).Nonempty
  · obtain ⟨_,G,b,hG,he,hz,hs,_⟩ := h
    let : Fintype (LocalResidue w) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hq₂
    obtain ⟨_,_,_,J,_,_,hj,_⟩ := hN h₂ h₃ hA hB hq₂ _ hz hs
    have ht := NormalizedFiber.minor_of_reduction (IsLocalRing.residue (LocalIntegers w))
      (LocalIntegers w).subtype (fun _ _ h=>Subtype.ext h) (cubicTangentMatrix b) J
    rw [cubicTangentMatrix_map,cubicTangentMatrix_map] at ht
    obtain ⟨L,hL,hstab⟩ := hM f _ G hG he J (ht hj)
    have hb := hCN w h₂ h₃ hA hB hq₁ f hf hd (fun i : L=>i.val) (by
      intro s hsn hsf
      obtain ⟨g,hg,z,hz,hg'⟩ := hstab s hsn hsf
      exact ⟨⟨g,hg⟩,z,hz,hg'⟩)
    rw [Fintype.card_coe] at hb
    exact ⟨hb.1,hb.2.trans (Nat.mul_le_mul_left C hL)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨inferInstance,by simp⟩

theorem smoothAdmissibleQuadricCosets_uniform (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (24:LocalResidue w)≠0 → (331776:LocalResidue w)≠0 → (191102976:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 20→LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a≠0 →
      Finite (smoothAdmissibleQuadricCosets w a) ∧ Nat.card (smoothAdmissibleQuadricCosets w a)≤C := by
  obtain ⟨C,N,hCN⟩ := smoothAdmissibleQuadricCosets_card (K:=K) hs
  obtain ⟨N',hN⟩ := quadric_smoothArrival_minor
  obtain ⟨M,hM⟩ := NormalizedFiber.quadric_stabilizer_list
  refine ⟨C*M,max N N',?_⟩
  intro w hu hA hB hq a ha
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  by_cases h : (smoothAdmissibleQuadricCosets w a).Nonempty
  · obtain ⟨_,G,H,b,hG,he,hz,hreg,_⟩ := h
    let : Fintype (LocalResidue w) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hq₂
    obtain ⟨_,_,_,J,_,_,hj,_⟩ := hN hu hA hB hq₂ _ hz hreg
    have ht := NormalizedFiber.minor_of_reduction (IsLocalRing.residue (LocalIntegers w))
      (LocalIntegers w).subtype (fun _ _ h=>Subtype.ext h) (quadricTangentMatrix b) J
    rw [quadricTangentMatrix_map,quadricTangentMatrix_map] at ht
    obtain ⟨L,hL,hstab⟩ := hM _ _ G H hG he J (ht hj)
    have hb := hCN w hu hA hB hq₁ a ha (fun i : L=>i.val.1) (fun i : L=>i.val.2) (by
      intro s t hst hf
      obtain ⟨p,hp,z,v,hz,hv,hg',hh'⟩ := hstab s t hst hf
      exact ⟨⟨p,hp⟩,z,v,hz,hv,hg',hh'⟩)
    rw [Fintype.card_coe] at hb
    exact ⟨hb.1,hb.2.trans (Nat.mul_le_mul_left C hL)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨inferInstance,by simp⟩

theorem smoothAdmissiblePfaffianCosets_uniform (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (hI : FisherPfaffianIntegralInvariantsInput) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (30:LocalResidue w)≠0 → (1296:LocalResidue w)≠0 → (46656:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 50→LocalIntegers w),
      integralPolynomialValue w pfaffianDiscriminantPolynomial a≠0 →
      Finite (smoothAdmissiblePfaffianCosets w hD a) ∧ Nat.card (smoothAdmissiblePfaffianCosets w hD a)≤C := by
  obtain ⟨N₀⟩ := pfaffianNormalizedPair_nonempty hInv hD hI
  obtain ⟨C,N,hCN⟩ := smoothAdmissiblePfaffianCosets_card (K:=K) hs hInv hD N₀
  obtain ⟨N',hN⟩ := pfaffian_smoothArrival_minor hInv hD N₀
  obtain ⟨M,hM⟩ := NormalizedFiber.pfaffian_stabilizer_list
  refine ⟨C*M,max N N',?_⟩
  intro w hu hA hB hq a ha
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  by_cases h : (smoothAdmissiblePfaffianCosets w hD a).Nonempty
  · obtain ⟨_,G,H,b,hG,he,hz,hreg,_⟩ := h
    let : Fintype (LocalResidue w) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hq₂
    obtain ⟨_,_,_,J,_,_,hj,_⟩ := hN hu hA hB hq₂ _ hz hreg
    have ht := NormalizedFiber.minor_of_reduction (IsLocalRing.residue (LocalIntegers w))
      (LocalIntegers w).subtype (fun _ _ h=>Subtype.ext h) (pfaffianTangentMatrix b) J
    rw [pfaffianTangentMatrix_map,pfaffianTangentMatrix_map] at ht
    obtain ⟨L,hL,hstab⟩ := hM _ _ G H hG he J (ht hj)
    have hb := hCN w hu hA hB hq₁ a ha (fun i : L=>i.val.1) (fun i : L=>i.val.2) (by
      intro s t hst hf
      obtain ⟨p,hp,z,v,hz,hv,hg',hh'⟩ := hstab s t hst hf
      exact ⟨⟨p,hp⟩,z,v,hz,hv,hg',hh'⟩)
    rw [Fintype.card_coe] at hb
    exact ⟨hb.1,hb.2.trans (Nat.mul_le_mul_left C hL)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨inferInstance,by simp⟩


end SelmerRank
