import SelmerRank.QuarticCriticalPolynomial
import SelmerRank.QuarticLocalSmooth

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix Polynomial NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localResidue_nonzero_iff_valuation_one (x : LocalIntegers v) :
    IsLocalRing.residue (LocalIntegers v) x≠0 ↔ localValuation v (x:LocalField v)=1 := by
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,IsLocalRing.notMem_maximalIdeal,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  rfl

def quarticShrunk (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ) :
    BinaryQuartic (LocalField v) :=
  ((f.translate a).map (LocalIntegers v).subtype).transform !![localUniformizerPow v k,0;0,1]

theorem quarticShrunk_coefficients (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ) :
    let q := f.translate a
    let t := localUniformizerPow v k
    quarticShrunk v f a k=⟨t^2*q.a₀,t*q.a₁,q.a₂,(q.a₃:LocalField v)/t,(q.a₄:LocalField v)/t^2⟩ := by
  dsimp [quarticShrunk]
  rw [BinaryQuartic.transform_diagonal _ _ (localUniformizerPow_nonzero v k)]
  rfl

def SmoothAffineChart (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ) : Prop :=
  0<k ∧ ∃ hi : (quarticShrunk v f a k).IsLocalIntegral v,
    localQuarticSmooth v (quarticShrunk v f a k) hi

/-- Necessary conditions for a smooth nonzero-depth Cartan arrival.
The translated second coefficient is a unit, F(a) and F'(a)
have orders at least 2k and k, and the critical discriminant
has exact order 2k. -/
theorem smoothAffineChart_conditions (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ)
    (hs : SmoothAffineChart v f a k) :
    let q := f.translate a
    localValuation v (q.a₂:LocalField v)=1 ∧
    localValuation v (q.a₄:LocalField v)≤residueThreshold (2*k) ∧
    localValuation v (q.a₃:LocalField v)≤residueThreshold k ∧
    localValuation v (q.criticalDiscriminant:LocalField v)=residueThreshold (2*k) := by
  obtain ⟨hk,hi,hs⟩ := hs
  let q := f.translate a
  let g := quarticShrunk v f a k
  let t := localUniformizerPow v k
  have ht : t≠0 := localUniformizerPow_nonzero v k
  have htv := localUniformizerPow_value v k
  have he : g=⟨t^2*q.a₀,t*q.a₁,q.a₂,(q.a₃:LocalField v)/t,(q.a₄:LocalField v)/t^2⟩ :=
    quarticShrunk_coefficients v f a k
  let gl := g.integralLift v hi
  let gr := localQuarticResidue v g hi
  have h₀ : gr.a₀=0 := by
    have h : localValuation v (g.a₀)≤residueThreshold 1 := by
      rw [he]; change localValuation v (t^2*q.a₀)≤_
      rw [map_mul,map_pow,htv,residueThreshold_pow]
      exact (mul_le_of_le_one_right zero_le q.a₀.property).trans (residueThreshold_antitone (by omega))
    change IsLocalRing.residue _ gl.a₀=0
    rw [IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one]
    exact h
  have h₁ : gr.a₁=0 := by
    have h : localValuation v (g.a₁)≤residueThreshold 1 := by
      rw [he]; change localValuation v (t*q.a₁)≤_
      rw [map_mul,htv]
      exact (mul_le_of_le_one_right zero_le q.a₁.property).trans (residueThreshold_antitone hk)
    change IsLocalRing.residue _ gl.a₁=0
    rw [IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one]
    exact h
  obtain ⟨ha,hb⟩ := gr.infinity_double_smooth_iff h₀ h₁ (tameResidue_two_ne_zero v hv) (tameResidue_three_ne_zero v hv) |>.mp hs
  have hA : localValuation v (q.a₂:LocalField v)=1 := by
    have ha' : localValuation v g.a₂=1 := (localResidue_nonzero_iff_valuation_one v gl.a₂).mp ha
    rw [he] at ha'
    exact ha'
  have hE : localValuation v (q.a₄:LocalField v)≤residueThreshold (2*k) := by
    have h4 : localValuation v g.a₄≤1 := hi.2.2.2.2
    rw [he] at h4
    change localValuation v ((q.a₄:LocalField v)/t^2)≤1 at h4
    rw [map_div₀,map_pow,htv,residueThreshold_pow,
      div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)] at h4
    exact h4
  have hD : localValuation v (q.a₃:LocalField v)≤residueThreshold k := by
    have h3 : localValuation v g.a₃≤1 := hi.2.2.2.1
    rw [he] at h3
    change localValuation v ((q.a₃:LocalField v)/t)≤1 at h3
    rw [map_div₀,htv,div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)] at h3
    exact h3
  have hb' : IsLocalRing.residue _ gl.criticalDiscriminant≠0 := by
    unfold BinaryQuartic.criticalDiscriminant
    rw [map_sub,map_mul,map_mul,map_ofNat,map_pow]
    exact hb
  have hB := (localResidue_nonzero_iff_valuation_one v gl.criticalDiscriminant).mp hb'
  have hcrit : (q.criticalDiscriminant:LocalField v)=t^2*(gl.criticalDiscriminant:LocalField v) := by
    change 4*(q.a₂:LocalField v)*q.a₄-(q.a₃:LocalField v)^2 =
      t^2*(4*g.a₂*g.a₄-g.a₃^2)
    rw [he]
    change 4*(q.a₂:LocalField v)*q.a₄-(q.a₃:LocalField v)^2 =
      t^2*(4*(q.a₂:LocalField v)*((q.a₄:LocalField v)/t^2)-((q.a₃:LocalField v)/t)^2)
    field_simp [ht]
  refine ⟨hA,hE,hD,?_⟩
  rw [hcrit,map_mul,map_pow,htv,hB,mul_one,residueThreshold_pow]

end SelmerRank
