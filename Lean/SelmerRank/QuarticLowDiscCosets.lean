import SelmerRank.QuarticLocalAdmissible
import SelmerRank.LocalMatrixCartan

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix
open scoped Classical NumberField

namespace SelmerRank

theorem BinaryQuartic.discInvariant_zero_of_last_square {R : Type} [CommRing R]
    (f : BinaryQuartic R) (h3 : f.a₃^2=0) (h4 : f.a₄=0) :
    f.discInvariant=0 := by
  have he : f.discInvariant=f.a₃^2*(486*f.a₀*f.a₁*f.a₃*f.a₂-108*f.a₀*f.a₂^3-
      729*f.a₀^2*f.a₃^2+27*f.a₁^2*f.a₂^2-108*f.a₁^3*f.a₃) := by
    unfold BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
    rw [h4]
    ring
  rw [he,h3,zero_mul]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quartic_diagonal_integral_disc_bound_twice (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (t : LocalField v) (ht : t≠0)
    (k : ℕ) (hval : localValuation v t=residueThreshold k)
    (hg : (f.transform !![t,0;0,1]).IsLocalIntegral v) :
    (f.integralLift v hf).discInvariant∈localResidueIdeal v (2*k) := by
  rw [BinaryQuartic.transform_diagonal f t ht] at hg
  have h3 : localValuation v (f.a₃/t)≤1 := hg.2.2.2.1
  have h4 : localValuation v (f.a₄/t^2)≤1 := hg.2.2.2.2
  rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr ht),hval] at h3
  rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr (pow_ne_zero _ ht)),map_pow,hval,
    residueThreshold_pow] at h4
  have h3' : (f.integralLift v hf).a₃^2∈localResidueIdeal v (2*k) := by
    change localValuation v (f.a₃^2)≤residueThreshold (2*k)
    rw [map_pow,←residueThreshold_pow]
    exact pow_le_pow_left' h3 2
  have h4' : (f.integralLift v hf).a₄∈localResidueIdeal v (2*k) := h4
  let I := localResidueIdeal v (2*k)
  rw [←Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant (f.integralLift v hf) (Ideal.Quotient.mk I)]
  apply BinaryQuartic.discInvariant_zero_of_last_square
  · change (Ideal.Quotient.mk I (f.integralLift v hf).a₃)^2=0
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3'
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr h4'

theorem quartic_diagonal_twice_le_discOrder (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0) (t : LocalField v) (ht : t≠0)
    (k : ℕ) (hval : localValuation v t=residueThreshold k)
    (hg : (f.transform !![t,0;0,1]).IsLocalIntegral v) :
    2*k≤localNatOrder v (f.integralLift v hf).discInvariant := by
  have h := quartic_diagonal_integral_disc_bound_twice v f hf t ht k hval hg
  rw [localResidueIdeal_iff] at h
  refine h.resolve_left fun hz=>hd ?_
  have he := congrArg (fun a : LocalIntegers v=>(a:LocalField v)) hz
  change ((f.integralLift v hf).discInvariant:LocalField v)=0 at he
  simpa only [BinaryQuartic.integralLift_discInvariant] using he

theorem quartic_cartan_twice_bound (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0) (g : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hg : g.det≠0) (hfg : (f.transform g).IsLocalIntegral v) :
    ∃ (z : LocalField v) (k : ℕ),z≠0 ∧ 2*k≤localNatOrder v (f.integralLift v hf).discInvariant ∧
      ∃ u w : Matrix (Fin 2) (Fin 2) (LocalField v),localGL2 v u ∧ localGL2 v w ∧
        g=z • (u*!![localUniformizerPow v k,0;0,1]*w) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨z,k,hz,u,w,hu,hw,he⟩ := matrix2_local_cartan_pow v g hg
  let f' := f.transform u
  have hf' : f'.IsLocalIntegral v := f.transform_localGL2_integral v hf u hu
  have hf'_disc : f'.discInvariant=f.discInvariant := by
    unfold f' BinaryQuartic.discInvariant
    rw [f.transform_I u (localGL2_det_ne_zero v hu),f.transform_J u (localGL2_det_ne_zero v hu)]
  have hfg' : (f'.transform !![localUniformizerPow v k,0;0,1]).IsLocalIntegral v := by
    have hs : z • (u*!![localUniformizerPow v k,0;0,1]*w)=
        (z • 1)*(u*!![localUniformizerPow v k,0;0,1]*w) := by rw [Matrix.smul_mul,Matrix.one_mul]
    rw [he,hs,←BinaryQuartic.transform_mul,BinaryQuartic.transform_scalar f z hz,
      ←BinaryQuartic.transform_mul,←BinaryQuartic.transform_mul] at hfg
    exact (BinaryQuartic.transform_localGL2_integral_iff v _ w hw).mp hfg
  have hk := quartic_diagonal_twice_le_discOrder v f' hf' (hf'_disc.trans_ne hd)
    (localUniformizerPow v k) (localUniformizerPow_nonzero v k) k (localUniformizerPow_value v k) hfg'
  have he' : (f'.integralLift v hf').discInvariant=(f.integralLift v hf).discInvariant := by
    apply Subtype.ext
    rw [BinaryQuartic.integralLift_discInvariant,BinaryQuartic.integralLift_discInvariant,hf'_disc]
  rw [he'] at hk
  exact ⟨z,k,hz,hk,u,w,hu,hw,he⟩

/-- In discriminant orders zero and one, every integral arrival is
already in the integral projective coset. -/
theorem admissibleQuarticCosets_low_disc_card (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant≤1) :
    Nat.card (admissibleQuarticCosets v f)=1 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let q₀ : admissibleQuarticCosets v f := ⟨Quotient.mk (localProjectiveRightSetoid v) 1,
    1,by simp,by rw [BinaryQuartic.transform_one]; exact hf,rfl⟩
  have he (q : admissibleQuarticCosets v f) : q=q₀ := by
    obtain ⟨g,hg,hfg,hq⟩ := q.property
    obtain ⟨z,k,hz,hk,u,w,hu,hw,hgw⟩ := quartic_cartan_twice_bound v f hf hd g hg hfg
    have hk0 : k=0 := by omega
    rw [hk0,localUniformizerPow_zero] at hgw
    apply Subtype.ext
    change q.val=Quotient.mk (localProjectiveRightSetoid v) 1
    rw [←hq]
    apply Quotient.sound
    apply localProjectiveRightRel_symm v
    have hId : (!![1,0;0,1]:Matrix (Fin 2) (Fin 2) (LocalField v))=1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hId,Matrix.mul_one] at hgw
    exact ⟨z,hz,u*w,localGL2_mul v hu hw,by simpa only [Matrix.one_mul] using hgw⟩
  let : Subsingleton (admissibleQuarticCosets v f) := ⟨fun a b=>(he a).trans (he b).symm⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨q₀⟩⟩

theorem localQuarticAdmissible_low_disc_card (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant≤1) :
    Nat.card (LocalQuarticAdmissible v f)=1 := by
  rw [localQuarticAdmissible_card]
  exact admissibleQuarticCosets_low_disc_card v f hf hd hν

end SelmerRank
