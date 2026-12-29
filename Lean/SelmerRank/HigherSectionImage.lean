import SelmerRank.HigherSectionMinor

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem quadricSLChart_coeff_map (φ : R→+*S) (a : Fin 20→R) (i : Fin 20) :
    map φ (quadricSLChart a i)=quadricSLChart (fun j=>φ (a j)) i := by
  have h := quadricSLChart_eval₂
    ((MvPolynomial.C : S→+*MvPolynomial (Fin 18) S).comp φ) a X i
  rw [←MvPolynomial.eval₂_map,eval₂_eta] at h
  exact h

theorem pfaffianSLChart_coeff_map (φ : R→+*S) (a : Fin 50→R) (i : Fin 50) :
    map φ (pfaffianSLChart a i)=pfaffianSLChart (fun j=>φ (a j)) i := by
  have h := pfaffianSLChart_eval₂
    ((MvPolynomial.C : S→+*MvPolynomial (Fin 48) S).comp φ) a X i
  rw [←MvPolynomial.eval₂_map,eval₂_eta] at h
  exact h

/-- The constants depend on the polynomial chart over its parameter ring.
Passing from projected coordinates to the entire chart can only increase
the cardinality of the image. -/
theorem projectedChart_image_bound {d r : ℕ}
    (p : Fin r→MvPolynomial (Fin d) R) (π : Fin d→Fin r) :
    ∃ M D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (φ : R→+*k),
      2*D<Fintype.card k →
      (Matrix.of fun i j=>eval 0 (pderiv j (map φ (p (π i))))).det≠0 →
      (Fintype.card k)^d≤2*M*(Finset.univ.image
        (fun t : Fin d→k=>fun i=>eval t (map φ (p i)))).card := by
  obtain ⟨M,D,h⟩ := regularPolynomialImage_bound (p ∘ π)
  refine ⟨M,D,?_⟩
  intro k _ _ φ hq hj
  have hb := h φ 0 hq hj
  let U := Finset.univ.image (fun t : Fin d→k=>fun i=>eval t (map φ (p i)))
  have he : (Finset.univ.image (fun t : Fin d→k=>fun i=>eval t (map φ (p (π i))))) =
      U.image (fun x i=>x (π i)) := by
    simp [U,Finset.image_image,Function.comp_def]
  change Fintype.card k^d≤2*M*(Finset.univ.image
    (fun t : Fin d→k=>fun i=>eval t (map φ (p (π i))))).card at hb
  rw [he] at hb
  exact hb.trans (Nat.mul_le_mul_left (2*M) Finset.card_image_le)

/-- The actual integral section of the level 4 chart has
a uniformly large image over the residue field. -/
theorem quadricSLChart_section_image_bound :
    ∃ M D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (A B : k),
      (24:k)≠0 → 2*D<Fintype.card k →
      (Fintype.card k)^18≤2*M*(Finset.univ.image
        (fun t : Fin 18→k=>fun i : Fin 20=>eval t
          (quadricSLChart (SectionKernel.quadricSection A B) i))).card := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let p (i : Fin 20) : MvPolynomial (Fin 18) R₀ :=
    quadricSLChart (SectionKernel.quadricSection (X 0) (X 1)) i
  obtain ⟨M,D,h⟩ := projectedChart_image_bound p quadricSectionProjection
  refine ⟨M,D,?_⟩
  intro k _ _ A B hu hq
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![A,B]
  have hφA : φ (MvPolynomial.X 0)=A := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 0))=A
    rw [MvPolynomial.eval₂_X]
    rfl
  have hφB : φ (MvPolynomial.X 1)=B := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 1))=B
    rw [MvPolynomial.eval₂_X]
    rfl
  have hmap (i : Fin 20) : map φ (p i)=
      quadricSLChart (SectionKernel.quadricSection A B) i := by
    dsimp [p]
    rw [quadricSLChart_coeff_map]
    congr 1
    funext j
    fin_cases j <;> simp [SectionKernel.quadricSection,hφA,hφB,map_ofNat]
  have hj : (Matrix.of fun i j=>eval 0 (pderiv j (map φ (p (quadricSectionProjection i))))).det≠0 := by
    simp_rw [hmap]
    exact quadricSLChart_section_minor A B hu
  have hb := h φ hq hj
  simp_rw [hmap] at hb
  exact hb

/-- The actual integral section of the level 5 chart has
a uniformly large image over the residue field. -/
theorem pfaffianSLChart_section_image_bound :
    ∃ M D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (A B : k),
      (30:k)≠0 → 2*D<Fintype.card k →
      (Fintype.card k)^48≤2*M*(Finset.univ.image
        (fun t : Fin 48→k=>fun i : Fin 50=>eval t
          (pfaffianSLChart (SectionKernel.pfaffianSection A B) i))).card := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let p (i : Fin 50) : MvPolynomial (Fin 48) R₀ :=
    pfaffianSLChart (SectionKernel.pfaffianSection (X 0) (X 1)) i
  obtain ⟨M,D,h⟩ := projectedChart_image_bound p pfaffianSectionProjection
  refine ⟨M,D,?_⟩
  intro k _ _ A B hu hq
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![A,B]
  have hφA : φ (MvPolynomial.X 0)=A := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 0))=A
    rw [MvPolynomial.eval₂_X]
    rfl
  have hφB : φ (MvPolynomial.X 1)=B := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 1))=B
    rw [MvPolynomial.eval₂_X]
    rfl
  have hmap (i : Fin 50) : map φ (p i)=
      pfaffianSLChart (SectionKernel.pfaffianSection A B) i := by
    dsimp [p]
    rw [pfaffianSLChart_coeff_map]
    congr 1
    funext j
    fin_cases j <;> simp [SectionKernel.pfaffianSection,hφA,hφB]
  have hj : (Matrix.of fun i j=>eval 0 (pderiv j (map φ (p (pfaffianSectionProjection i))))).det≠0 := by
    simp_rw [hmap]
    exact pfaffianSLChart_section_minor A B hu
  have hb := h φ hq hj
  simp_rw [hmap] at hb
  exact hb

end SelmerRank
