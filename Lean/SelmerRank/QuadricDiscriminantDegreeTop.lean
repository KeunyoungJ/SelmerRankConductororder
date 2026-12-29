import SelmerRank.PolynomialDegreeTop
import SelmerRank.QuarticFirstOrder

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank

variable {R : Type} [CommRing R]

def QuarticDegreeTop (d : ℕ) (f : BinaryQuartic R[X]) (g : BinaryQuartic R) : Prop :=
  ∀ i, PolynomialDegreeTop d (f.coeffs i) (g.coeffs i)

namespace QuarticDegreeTop

theorem invariantI {d : ℕ} {f : BinaryQuartic R[X]} {g : BinaryQuartic R}
    (h : QuarticDegreeTop d f g) : PolynomialDegreeTop (2*d) f.I g.I := by
  have h0 : PolynomialDegreeTop d f.a₀ g.a₀ := h 0
  have h1 : PolynomialDegreeTop d f.a₁ g.a₁ := h 1
  have h2 : PolynomialDegreeTop d f.a₂ g.a₂ := h 2
  have h3 : PolynomialDegreeTop d f.a₃ g.a₃ := h 3
  have h4 : PolynomialDegreeTop d f.a₄ g.a₄ := h 4
  have hi₁ := (h0.C_mul 12).mul h4
  have hi₂ := (h1.C_mul 3).mul h3
  have hi₃ := h2.pow 2
  rw [show d+d=2*d by omega] at hi₁ hi₂
  simpa only [BinaryQuartic.I,Polynomial.C_ofNat] using (hi₁.sub hi₂).add hi₃

theorem invariantJ {d : ℕ} {f : BinaryQuartic R[X]} {g : BinaryQuartic R}
    (h : QuarticDegreeTop d f g) : PolynomialDegreeTop (3*d) f.J g.J := by
  have h0 : PolynomialDegreeTop d f.a₀ g.a₀ := h 0
  have h1 : PolynomialDegreeTop d f.a₁ g.a₁ := h 1
  have h2 : PolynomialDegreeTop d f.a₂ g.a₂ := h 2
  have h3 : PolynomialDegreeTop d f.a₃ g.a₃ := h 3
  have h4 : PolynomialDegreeTop d f.a₄ g.a₄ := h 4
  have h₁ := ((h0.C_mul 72).mul h2).mul h4
  have h₂ := ((h1.C_mul 9).mul h2).mul h3
  have h₃ := (h0.C_mul 27).mul (h3.pow 2)
  have h₄ := ((h1.pow 2).C_mul 27).mul h4
  have h₅ := (h2.pow 3).C_mul 2
  rw [show d+d+d=3*d by omega] at h₁ h₂
  rw [show d+2*d=3*d by omega] at h₃
  rw [show 2*d+d=3*d by omega] at h₄
  simpa only [BinaryQuartic.J,Polynomial.C_ofNat] using ((((h₁.add h₂).sub h₃).sub h₄).sub h₅)

theorem disc {d : ℕ} {f : BinaryQuartic R[X]} {g : BinaryQuartic R}
    (h : QuarticDegreeTop d f g) : PolynomialDegreeTop (6*d) f.discInvariant g.discInvariant := by
  have hI := (h.invariantI.pow 3).C_mul 4
  have hJ := h.invariantJ.pow 2
  rw [show 3*(2*d)=6*d by omega] at hI
  rw [show 2*(3*d)=6*d by omega] at hJ
  simpa only [BinaryQuartic.discInvariant,Polynomial.C_ofNat] using hI.sub hJ

theorem scaleCoeffs {d : ℕ} {f : BinaryQuartic R[X]} {g : BinaryQuartic R}
    (h : QuarticDegreeTop d f g) (c : R) : QuarticDegreeTop d (f.scaleCoeffs (C c)) (g.scaleCoeffs c) := by
  intro i
  fin_cases i
  · exact (h 0).C_mul c
  · exact (h 1).C_mul c
  · exact (h 2).C_mul c
  · exact (h 3).C_mul c
  · exact (h 4).C_mul c

theorem sum {ι : Type} (S : Finset ι) (d : ℕ)
    (f : ι → BinaryQuartic R[X]) (g : ι → BinaryQuartic R)
    (h : ∀ i∈S, QuarticDegreeTop d (f i) (g i)) :
    QuarticDegreeTop d (BinaryQuartic.sum S f) (BinaryQuartic.sum S g) := by
  intro i
  fin_cases i
  · exact PolynomialDegreeTop.sum S d _ _ (fun j hj=>h j hj 0)
  · exact PolynomialDegreeTop.sum S d _ _ (fun j hj=>h j hj 1)
  · exact PolynomialDegreeTop.sum S d _ _ (fun j hj=>h j hj 2)
  · exact PolynomialDegreeTop.sum S d _ _ (fun j hj=>h j hj 3)
  · exact PolynomialDegreeTop.sum S d _ _ (fun j hj=>h j hj 4)

end QuarticDegreeTop

theorem fourLinearQuartic_degreeTop (a b : Fin 4 → R[X]) (A B : Fin 4 → R)
    (ha : ∀ i, PolynomialDegreeTop 1 (a i) (A i))
    (hb : ∀ i, PolynomialDegreeTop 1 (b i) (B i)) :
    QuarticDegreeTop 4 (fourLinearQuartic a b) (fourLinearQuartic A B) := by
  intro i
  fin_cases i
  · exact (((ha 0).mul (ha 1)).mul (ha 2)).mul (ha 3)
  · exact ((((hb 0).mul (ha 1)).mul (ha 2)).mul (ha 3)).add
      ((((ha 0).mul (hb 1)).mul (ha 2)).mul (ha 3)) |>.add
      ((((ha 0).mul (ha 1)).mul (hb 2)).mul (ha 3)) |>.add
      ((((ha 0).mul (ha 1)).mul (ha 2)).mul (hb 3))
  · exact (((((hb 0).mul (hb 1)).mul (ha 2)).mul (ha 3)).add
      ((((hb 0).mul (ha 1)).mul (hb 2)).mul (ha 3))).add
      ((((hb 0).mul (ha 1)).mul (ha 2)).mul (hb 3)) |>.add
      ((((ha 0).mul (hb 1)).mul (hb 2)).mul (ha 3)) |>.add
      ((((ha 0).mul (hb 1)).mul (ha 2)).mul (hb 3)) |>.add
      ((((ha 0).mul (ha 1)).mul (hb 2)).mul (hb 3))
  · exact ((((ha 0).mul (hb 1)).mul (hb 2)).mul (hb 3)).add
      ((((hb 0).mul (ha 1)).mul (hb 2)).mul (hb 3)) |>.add
      ((((hb 0).mul (hb 1)).mul (ha 2)).mul (hb 3)) |>.add
      ((((hb 0).mul (hb 1)).mul (hb 2)).mul (ha 3))
  · exact (((hb 0).mul (hb 1)).mul (hb 2)).mul (hb 3)

/-- Resolvent formation preserves the top degree four in an affine
line of pairs of Gram matrices. Its top quartic is the actual resolvent
of the direction pair. -/
theorem quadricResolvent_degreeTop (Q P : Matrix (Fin 4) (Fin 4) R[X])
    (A B : Matrix (Fin 4) (Fin 4) R)
    (hQ : ∀ i j, PolynomialDegreeTop 1 (Q i j) (A i j))
    (hP : ∀ i j, PolynomialDegreeTop 1 (P i j) (B i j)) :
    QuarticDegreeTop 4 (quadricResolventQuartic Q P) (quadricResolventQuartic A B) := by
  unfold quadricResolventQuartic
  have h₁ : ∀ σ : Equiv.Perm (Fin 4),
      QuarticDegreeTop 4 (fourLinearQuartic (fun i=>Q (σ i) i) (fun i=>P (σ i) i))
        (fourLinearQuartic (fun i=>A (σ i) i) (fun i=>B (σ i) i)) :=
    fun σ=>fourLinearQuartic_degreeTop _ _ _ _ (fun i=>hQ (σ i) i) (fun i=>hP (σ i) i)
  have h₂ : ∀ σ : Equiv.Perm (Fin 4),
      QuarticDegreeTop 4
        ((fourLinearQuartic (fun i=>Q (σ i) i) (fun i=>P (σ i) i)).scaleCoeffs
          ((Equiv.Perm.sign σ:ℤ):R[X]))
        ((fourLinearQuartic (fun i=>A (σ i) i) (fun i=>B (σ i) i)).scaleCoeffs
          ((Equiv.Perm.sign σ:ℤ):R)) := by
    intro σ
    simpa only [map_intCast] using (h₁ σ).scaleCoeffs ((Equiv.Perm.sign σ:ℤ):R)
  simpa only [Polynomial.C_ofNat] using (QuarticDegreeTop.sum Finset.univ 4 _ _ (fun σ _=>h₂ σ)).scaleCoeffs 16

theorem quadricDiscriminant_degreeTop (Q P : Matrix (Fin 4) (Fin 4) R[X])
    (A B : Matrix (Fin 4) (Fin 4) R)
    (hQ : ∀ i j, PolynomialDegreeTop 1 (Q i j) (A i j))
    (hP : ∀ i j, PolynomialDegreeTop 1 (P i j) (B i j)) :
    PolynomialDegreeTop 24 (quadricResolventQuartic Q P).discInvariant
      (quadricResolventQuartic A B).discInvariant :=
  (quadricResolvent_degreeTop Q P A B hQ hP).disc

end SelmerRank
