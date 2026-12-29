import SelmerRank.GlobalInertiaResidue
import SelmerRank.QuarticRootFieldRamification

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

theorem valuation_le_one_liesOver (v : FinitePrime K) (w : FinitePrime L)
    [w.asIdeal.LiesOver v.asIdeal] (x : K)
    (h : localValuation v (algebraMap K (LocalField v) x)≤1) :
    w.valuation L (algebraMap K L x)≤1 := by
  rw [← valuation_liesOver L v w,← localValuation_algebraMap]
  exact pow_le_one₀ zero_le h

def quarticPrimeLift (f : BinaryQuartic K) (v : FinitePrime K) (w : FinitePrime L)
    [w.asIdeal.LiesOver v.asIdeal]
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) :
    BinaryQuartic (w.valuation L).valuationSubring :=
  ⟨⟨algebraMap K L f.a₀,valuation_le_one_liesOver v w _ hf.1⟩,
    ⟨algebraMap K L f.a₁,valuation_le_one_liesOver v w _ hf.2.1⟩,
    ⟨algebraMap K L f.a₂,valuation_le_one_liesOver v w _ hf.2.2.1⟩,
    ⟨algebraMap K L f.a₃,valuation_le_one_liesOver v w _ hf.2.2.2.1⟩,
    ⟨algebraMap K L f.a₄,valuation_le_one_liesOver v w _ hf.2.2.2.2⟩⟩

theorem quarticPrimeLift_map (f : BinaryQuartic K) (v : FinitePrime K) (w : FinitePrime L)
    [w.asIdeal.LiesOver v.asIdeal] (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) :
    (quarticPrimeLift f v w hf).map (w.valuation L).valuationSubring.subtype=f.map (algebraMap K L) := rfl

theorem quarticPrimeLift_disc_residue_ne_zero (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (v : FinitePrime K) (w : FinitePrime L) [w.asIdeal.LiesOver v.asIdeal]
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) (h : quarticLocalDiscOrder f v hf=0) :
    IsLocalRing.residue _ (quarticPrimeLift f v w hf).discInvariant≠0 := by
  have hunit := f.localDisc_unit v hd hf h
  have hv := (adicCompletionIntegers.isUnit_iff_valued_eq_one).mp hunit
  change localValuation v (↑((f.map (algebraMap K (LocalField v))).integralLift v hf).discInvariant:LocalField v)=1 at hv
  rw [BinaryQuartic.integralLift_discInvariant,BinaryQuartic.map_discInvariant,localValuation_algebraMap] at hv
  let g := quarticPrimeLift f v w hf
  have he : w.valuation L (g.discInvariant:L)=1 := by
    change w.valuation L ((w.valuation L).valuationSubring.subtype g.discInvariant)=1
    rw [← BinaryQuartic.map_discInvariant,quarticPrimeLift_map,BinaryQuartic.map_discInvariant,
      ← valuation_liesOver L v w,hv,one_pow]
  intro hz
  have hm := (IsLocalRing.residue_eq_zero_iff _).mp hz
  have hlt := (Valuation.mem_maximalIdeal_iff (v:=w.valuation L)).mp hm
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

theorem quarticPrimeLift_integral_root_fixed (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (v : FinitePrime K) (w : FinitePrime L) [w.asIdeal.LiesOver v.asIdeal]
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) (h : quarticLocalDiscOrder f v hf=0)
    (σ : w.asIdeal.inertia (L≃ₐ[K]L)) (x : L) (hx : w.valuation L x≤1)
    (hr : (f.map (algebraMap K L)).eval x 1=0) : σ.val x=x := by
  let A := (w.valuation L).valuationSubring
  let g := quarticPrimeLift f v w hf
  let x₀ : A := ⟨x,hx⟩
  let x₁ : A := ⟨σ.val x,globalInertia_fraction w σ x hx⟩
  have h0 : g.eval x₀ 1=0 := by
    apply A.subtype_injective
    rw [← g.map_eval_ring A.subtype,map_one,map_zero]
    change ((quarticPrimeLift f v w hf).map A.subtype).eval x 1=0
    rw [quarticPrimeLift_map]
    exact hr
  have h1 : g.eval x₁ 1=0 := by
    apply A.subtype_injective
    rw [← g.map_eval_ring A.subtype,map_one,map_zero]
    change ((quarticPrimeLift f v w hf).map A.subtype).eval (σ.val x) 1=0
    rw [quarticPrimeLift_map]
    have he := (f.map (algebraMap K L)).map_eval σ.val.toRingHom x 1
    have hm : (f.map (algebraMap K L)).map σ.val.toRingHom=f.map (algebraMap K L) := by
      cases f
      simp [BinaryQuartic.map,AlgEquiv.commutes]
    rw [hm,hr,map_zero,map_one] at he
    exact he
  have he := g.affine_root_reduction_injective (IsLocalRing.residue A)
    (quarticPrimeLift_disc_residue_ne_zero f hd v w hf h) x₁ x₀ h1 h0
    (globalInertia_fraction_residue w σ x hx)
  exact congrArg Subtype.val he

theorem BinaryQuartic.reverse_localIntegral (v : FinitePrime K) (f : BinaryQuartic (LocalField v))
    (h : f.IsLocalIntegral v) : f.reverse.IsLocalIntegral v :=
  ⟨h.2.2.2.2,h.2.2.2.1,h.2.2.1,h.2.1,h.1⟩

theorem quarticGlobal_affine_root_fixed (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (v : FinitePrime K) (w : FinitePrime L) [w.asIdeal.LiesOver v.asIdeal]
    (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v) (h : quarticLocalDiscOrder f v hf=0)
    (σ : w.asIdeal.inertia (L≃ₐ[K]L)) (x : L) (hr : (f.map (algebraMap K L)).eval x 1=0) :
    σ.val x=x := by
  rcases (w.valuation L).valuationSubring.mem_or_inv_mem x with hx|hx
  · exact quarticPrimeLift_integral_root_fixed f hd v w hf h σ x hx hr
  · by_cases hz : x=0
    · rw [hz,map_zero]
    · have hf' : (f.reverse.map (algebraMap K (LocalField v))).IsLocalIntegral v := by
        rw [BinaryQuartic.map_reverse]
        exact BinaryQuartic.reverse_localIntegral v _ hf
      have hd' : f.reverse.discInvariant≠0 := by rwa [BinaryQuartic.reverse_discInvariant]
      have h' : quarticLocalDiscOrder f.reverse v hf'=0 := by
        have h1 := quarticLocalDiscOrder_eq_coeffOrder f hd v hf
        have h2 := quarticLocalDiscOrder_eq_coeffOrder f.reverse hd' v hf'
        rw [BinaryQuartic.reverse_discInvariant,← h1,h] at h2
        exact_mod_cast h2
      have hr' : (f.reverse.map (algebraMap K L)).eval x⁻¹ 1=0 := by
        rw [BinaryQuartic.map_reverse,BinaryQuartic.reverse_eval]
        have he := (f.map (algebraMap K L)).eval_smul x⁻¹ x 1
        rw [inv_mul_cancel₀ hz,mul_one,hr,mul_zero] at he
        exact he
      have he := quarticPrimeLift_integral_root_fixed f.reverse hd' v w hf' h' σ x⁻¹ hx hr'
      rw [map_inv₀] at he
      exact inv_injective he

end SelmerRank
