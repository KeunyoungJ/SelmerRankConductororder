import SelmerRank.QuarticRootNormalization

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def BinaryQuartic.discInvariant (f : BinaryQuartic R) : R := 4*f.I^3-f.J^2

def BinaryQuartic.map (f : BinaryQuartic R) (φ : R →+* S) : BinaryQuartic S :=
  ⟨φ f.a₀,φ f.a₁,φ f.a₂,φ f.a₃,φ f.a₄⟩

theorem BinaryQuartic.map_discInvariant (f : BinaryQuartic R) (φ : R →+* S) :
    (f.map φ).discInvariant = φ f.discInvariant := by
  simp [BinaryQuartic.map,discInvariant,I,J,map_ofNat]

theorem BinaryQuartic.discInvariant_zero_of_double_root (f : BinaryQuartic R)
    (h3 : f.a₃ = 0) (h4 : f.a₄ = 0) : f.discInvariant = 0 := by
  unfold discInvariant I J
  rw [h3,h4]
  ring

theorem BinaryQuartic.discInvariant_mem_ideal (f : BinaryQuartic R) (I : Ideal R)
    (h3 : f.a₃ ∈ I) (h4 : f.a₄ ∈ I) : f.discInvariant ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,← f.map_discInvariant (Ideal.Quotient.mk I)]
  exact (f.map (Ideal.Quotient.mk I)).discInvariant_zero_of_double_root
    (Ideal.Quotient.eq_zero_iff_mem.mpr h3) (Ideal.Quotient.eq_zero_iff_mem.mpr h4)

variable {F : Type} [Field F]

theorem BinaryQuartic.transform_diagonal (f : BinaryQuartic F) (t : F) (ht : t ≠ 0) :
    f.transform !![t,0;0,1] = ⟨t^2*f.a₀,t*f.a₁,f.a₂,f.a₃/t,f.a₄/t^2⟩ := by
  unfold transform substitute scaleCoeffs
  rw [Matrix.det_fin_two_of]
  simp
  constructor <;> field_simp
  simp

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def BinaryQuartic.integralLift (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) : BinaryQuartic (LocalIntegers v) :=
  ⟨⟨f.a₀,hf.1⟩,⟨f.a₁,hf.2.1⟩,⟨f.a₂,hf.2.2.1⟩,⟨f.a₃,hf.2.2.2.1⟩,⟨f.a₄,hf.2.2.2.2⟩⟩

theorem BinaryQuartic.integralLift_discInvariant (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) :
    ((f.integralLift v hf).discInvariant : LocalField v) = f.discInvariant := by
  change (LocalIntegers v).subtype (f.integralLift v hf).discInvariant = _
  rw [← BinaryQuartic.map_discInvariant]
  rfl

theorem quartic_diagonal_integral_disc_bound (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (t : LocalField v) (ht : t ≠ 0)
    (k : ℕ) (hval : localValuation v t = residueThreshold k)
    (hg : (f.transform !![t,0;0,1]).IsLocalIntegral v) :
    (f.integralLift v hf).discInvariant ∈ localResidueIdeal v k := by
  rw [BinaryQuartic.transform_diagonal f t ht] at hg
  have h3 : localValuation v (f.a₃/t) ≤ 1 := hg.2.2.2.1
  have h4 : localValuation v (f.a₄/t^2) ≤ 1 := hg.2.2.2.2
  rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr ht),hval] at h3
  rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr (pow_ne_zero _ ht)),map_pow,hval,
    residueThreshold_pow] at h4
  have h4' : localValuation v f.a₄ ≤ residueThreshold k :=
    h4.trans (residueThreshold_antitone (by omega : k ≤ 2*k))
  apply BinaryQuartic.discInvariant_mem_ideal
  · exact h3
  · exact h4'

theorem quartic_diagonal_denominator_le_discOrder (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant ≠ 0) (t : LocalField v) (ht : t ≠ 0)
    (k : ℕ) (hval : localValuation v t = residueThreshold k)
    (hg : (f.transform !![t,0;0,1]).IsLocalIntegral v) :
    k ≤ localNatOrder v (f.integralLift v hf).discInvariant := by
  have h := quartic_diagonal_integral_disc_bound v f hf t ht k hval hg
  rw [localResidueIdeal_iff] at h
  refine h.resolve_left fun hz => hd ?_
  have he := congrArg (fun a : LocalIntegers v => (a : LocalField v)) hz
  change ((f.integralLift v hf).discInvariant : LocalField v) = 0 at he
  simpa only [BinaryQuartic.integralLift_discInvariant] using he

end SelmerRank
