import SelmerRank.CubicSmoothCosets
import SelmerRank.TernaryCubicPrecision
import SelmerRank.TameResidueField

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- Retain the output residue digit by applying the existing actual
integrality precision lemma to a difference divided by a uniformizer. -/
theorem cubicPrecision_residue_one_way (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v≠0)
    (j : ℕ) (hj : 6*localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1≤j)
    (he : f.LocalCongruent v h j) (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : g.det≠0)
    (hfg : (f.transform g).IsLocalIntegral v) :
    (h.transform g).IsLocalIntegral v ∧ (f.transform g).LocalCongruent v (h.transform g) 1 := by
  let π := localUniformizerPow v 1
  have hπ : π≠0 := localUniformizerPow_nonzero v 1
  let d := (f.difference h).scale π⁻¹
  let h' := f.difference d
  have hd' : f.difference h'=d := by
    apply Subtype.ext
    simp [h',TernaryCubic.difference]
  have hs : d.scale π=f.difference h := by
    dsimp [d]
    rw [TernaryCubic.scale_scale,mul_inv_cancel₀ hπ,TernaryCubic.scale_one]
  have hc : f.LocalCongruent v h' (j-1) := by
    intro i
    rw [←TernaryCubic.difference_coordinates,hd',show d=(f.difference h).scale π⁻¹ from rfl,
      TernaryCubic.scale_coordinates,TernaryCubic.difference_coordinates,map_mul,map_inv₀]
    rw [show localValuation v π=residueThreshold 1 from localUniformizerPow_value v 1]
    apply (inv_mul_le_iff₀ (show 0<residueThreshold 1 from WithZero.exp_pos)).mpr
    have hmul : residueThreshold 1*residueThreshold (j-1)=residueThreshold j := by
      unfold residueThreshold
      rw [←WithZero.exp_add]
      congr 1
      omega
    rw [hmul]
    exact he i
  have hInt := cubicPrecision_one_way v hInv f h' hf hd (j-1) (by omega) hc g hg hfg
  have hInt₀ := cubicPrecision_one_way v hInv f h hf hd j (by omega) he g hg hfg
  refine ⟨hInt₀,fun i=>?_⟩
  have hdiff : (f.transform g).difference (h.transform g)=
      ((f.transform g).difference (h'.transform g)).scale π := by
    rw [←TernaryCubic.difference_transform,←TernaryCubic.difference_transform,
      ←TernaryCubic.scale_transform,hd',hs]
  rw [←TernaryCubic.difference_coordinates,hdiff,TernaryCubic.scale_coordinates,
    TernaryCubic.difference_coordinates,map_mul,show localValuation v π=residueThreshold 1 from localUniformizerPow_value v 1]
  exact (mul_le_mul' le_rfl ((localValuation v).map_sub _ _ |>.trans (max_le (hfg i) (hInt i)))).trans_eq (mul_one _)

/-- The actual smooth admissible set is constant at the same
6(ν+1) precision used for all admissible cubic cosets. -/
theorem smoothAdmissibleCubicCosets_eq_of_congruent (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v)
    (hd : f.discriminant v≠0) (j : ℕ)
    (hj : 6*(localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1)≤j)
    (he : f.LocalCongruent v h j) :
    smoothAdmissibleCubicCosets v f=smoothAdmissibleCubicCosets v h := by
  let a := ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)
  let b := ternaryCubicDiscriminant (h.localIntegralCoeffs v hh)
  change 6*(localNatOrder v a+1)≤j at hj
  have ha : a≠0 := by
    intro hz
    apply hd
    rw [←f.localIntegralDiscriminant_map v hf]
    change (a:LocalField v)=0
    rw [hz,ZeroMemClass.coe_zero]
  have hprec : localNatOrder v a<j := by omega
  obtain ⟨hb,hν⟩ := localNatOrder_eq_of_congruent v ha j hprec
    (cubicLocalCongruent_discriminant v f h hf hh j he)
  change localNatOrder v b=localNatOrder v a at hν
  have hdh : h.discriminant v≠0 := by
    rw [←h.localIntegralDiscriminant_map v hh]
    exact fun hz=>hb (Subtype.ext hz)
  have hforward (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
      (hd : f.discriminant v≠0)
      (hj : 6*localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1≤j)
      (he : f.LocalCongruent v h j) : smoothAdmissibleCubicCosets v f⊆smoothAdmissibleCubicCosets v h := by
    rintro q ⟨g,c,hg,hc,hz,hs,rfl⟩
    have hfg : (f.transform g).IsLocalIntegral v := by
      rw [hc]
      intro i
      rw [TernaryCubic.coordinates_ofCoordinates]
      exact (c i).property
    obtain ⟨hh',hco⟩ := cubicPrecision_residue_one_way v hInv f h hf hd j hj he g hg hfg
    let b := (h.transform g).localIntegralCoeffs v hh'
    have hb : h.transform g=TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ b) :=
      (TernaryCubic.ofCoordinates_coordinates _).symm
    have hr : IsLocalRing.residue (LocalIntegers v) ∘ c=
        IsLocalRing.residue (LocalIntegers v) ∘ b := by
      funext i
      change IsLocalRing.residue (LocalIntegers v) (c i)=IsLocalRing.residue (LocalIntegers v) (b i)
      rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
      change localValuation v ((c i:LocalField v)-(b i:LocalField v))≤residueThreshold 1
      have hci : (c i:LocalField v)=(f.transform g).coordinates i := by
        rw [hc,TernaryCubic.coordinates_ofCoordinates]
        rfl
      rw [hci]
      exact hco i
    refine ⟨g,b,hg,hb,?_ ,?_ ,rfl⟩
    · rw [←hr]; exact hz
    · rw [←hr]; exact hs
  refine Set.Subset.antisymm (hforward f h hf hd (by change 6*localNatOrder v a+1≤j; omega) he) ?_
  apply hforward h f hh hdh ?_ (TernaryCubic.localCongruent_symm v he)
  change 6*localNatOrder v b+1≤j
  rw [hν]
  omega

end SelmerRank
