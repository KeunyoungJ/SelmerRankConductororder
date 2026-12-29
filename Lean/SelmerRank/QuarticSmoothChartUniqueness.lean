import SelmerRank.QuarticSmoothAffineChart

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Polynomial
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem smoothAffineChart_derivative_unit (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ)
    (hs : SmoothAffineChart v f a k) :
    localValuation v (↑(f.affinePolynomial.derivative.derivative.eval a):LocalField v)=1 := by
  obtain ⟨hA,_,_,_⟩ := smoothAffineChart_conditions v hv f a k hs
  rw [← f.translate_a2]
  change localValuation v (2*((f.translate a).a₂:LocalField v))=1
  rw [map_mul,(localTame_constants v hv).1,hA,mul_one]

theorem smoothAffineChart_derivative_small (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ)
    (hs : SmoothAffineChart v f a k) :
    localValuation v (↑(f.affinePolynomial.derivative.eval a):LocalField v)≤residueThreshold k := by
  rw [← f.translate_a3]
  exact (smoothAffineChart_conditions v hv f a k hs).2.2.1

theorem residueThreshold_strictAnti : StrictAnti residueThreshold := by
  intro a b h
  rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
  omega

/-- Within each mod-p root direction, smooth arrivals have the same
Cartan depth and congruent affine root coordinates at that depth.
The proof uses the actual derivative isometry and the critical
discriminant variation of order at least 3 min(k,l). -/
theorem smoothAffineChart_unique (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalIntegers v)) (a b : LocalIntegers v) (k l : ℕ)
    (ha : SmoothAffineChart v f a k) (hb : SmoothAffineChart v f b l)
    (hclose : localValuation v ((b:LocalField v)-a)≤residueThreshold 1) :
    k=l ∧ localValuation v ((b:LocalField v)-a)≤residueThreshold k := by
  let m := min k l
  have hmk : m≤k := min_le_left _ _
  have hml : m≤l := min_le_right _ _
  have hm : 0<m := lt_min ha.1 hb.1
  obtain ⟨hA,hE,hD,hcritA⟩ := smoothAffineChart_conditions v hv f a k ha
  obtain ⟨_,_,_,hcritB⟩ := smoothAffineChart_conditions v hv f b l hb
  have he := polynomial_smooth_distance v f.affinePolynomial.derivative a b hclose
    (smoothAffineChart_derivative_unit v hv f a k ha)
  have hnear : localValuation v ((b:LocalField v)-a)≤residueThreshold m := by
    rw [← he]
    exact ((localValuation v).map_sub _ _).trans (max_le
      ((smoothAffineChart_derivative_small v hv f b l hb).trans (residueThreshold_antitone hml))
      ((smoothAffineChart_derivative_small v hv f a k ha).trans (residueThreshold_antitone hmk)))
  let z : LocalIntegers v := b-a
  have hdiff := quarticCritical_translate_close v (f.translate a) z m
    (hE.trans (residueThreshold_antitone (by omega))) (hD.trans (residueThreshold_antitone hmk)) hnear
  rw [BinaryQuartic.translate_add,show a+z=b by dsimp [z]; ring] at hdiff
  change localValuation v (((f.translate b).criticalDiscriminant:LocalField v)-
    ((f.translate a).criticalDiscriminant:LocalField v))≤residueThreshold (3*m) at hdiff
  have hkl : k=l := by
    rcases lt_trichotomy k l with hlt|heq|hgt
    · have hval : localValuation v ((f.translate b).criticalDiscriminant:LocalField v)<
          localValuation v ((f.translate a).criticalDiscriminant:LocalField v) := by
        rw [hcritA,hcritB]
        exact residueThreshold_strictAnti (by omega)
      rw [(localValuation v).map_sub_eq_of_lt_right hval,hcritA] at hdiff
      have hm' : m=k := min_eq_left hlt.le
      rw [hm'] at hdiff
      exact False.elim ((not_lt_of_ge hdiff) (residueThreshold_strictAnti (by omega : 2*k<3*k)))
    · exact heq
    · have hval : localValuation v ((f.translate a).criticalDiscriminant:LocalField v)<
          localValuation v ((f.translate b).criticalDiscriminant:LocalField v) := by
        rw [hcritA,hcritB]
        exact residueThreshold_strictAnti (by omega)
      rw [(localValuation v).map_sub_eq_of_lt_left hval,hcritB] at hdiff
      have hm' : m=l := min_eq_right hgt.le
      rw [hm'] at hdiff
      exact False.elim ((not_lt_of_ge hdiff) (residueThreshold_strictAnti (by omega : 2*l<3*l)))
  exact ⟨hkl,hnear.trans (residueThreshold_antitone (by dsimp [m]; rw [hkl,min_self]))⟩

end SelmerRank
