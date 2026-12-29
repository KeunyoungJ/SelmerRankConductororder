import SelmerRank.QuarticPlaceContentThreshold
import SelmerRank.QuarticPrecision
import SelmerRank.QuarticRootFieldRamification

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem BinaryQuartic.map_I_ring {R S : Type} [CommRing R] [CommRing S]
    (f : BinaryQuartic R) (φ : R→+*S) : (f.map φ).I=φ f.I := by
  simp [BinaryQuartic.map,BinaryQuartic.I,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem BinaryQuartic.map_J_ring {R S : Type} [CommRing R] [CommRing S]
    (f : BinaryQuartic R) (φ : R→+*S) : (f.map φ).J=φ f.J := by
  simp [BinaryQuartic.map,BinaryQuartic.J,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem localValuation_le_iff_of_close (x y : LocalField v)
    (r : WithZero (Multiplicative ℤ)) (h : localValuation v (x-y)≤r) :
    localValuation v x≤r ↔ localValuation v y≤r := by
  constructor
  · intro hx
    have he := (localValuation v).map_sub x (x-y)
    rw [sub_sub_cancel] at he
    exact he.trans (max_le hx h)
  · intro hy
    have he := (localValuation v).map_add (x-y) y
    rw [sub_add_cancel] at he
    exact he.trans (max_le h hy)

theorem quarticCongruent_IJ (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (j : ℕ)
    (he : f.LocalCongruent v h j) :
    localValuation v (f.I-h.I)≤residueThreshold j ∧ localValuation v (f.J-h.J)≤residueThreshold j := by
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have heq : (f.integralLift v hf).map φ=(h.integralLift v hh).map φ := by
    apply BinaryQuartic.eq_of_coeff_eq
    · exact Ideal.Quotient.eq.mpr (he 0)
    · exact Ideal.Quotient.eq.mpr (he 1)
    · exact Ideal.Quotient.eq.mpr (he 2)
    · exact Ideal.Quotient.eq.mpr (he 3)
    · exact Ideal.Quotient.eq.mpr (he 4)
  have hI := congrArg BinaryQuartic.I heq
  have hJ := congrArg BinaryQuartic.J heq
  rw [BinaryQuartic.map_I_ring,BinaryQuartic.map_I_ring] at hI
  rw [BinaryQuartic.map_J_ring,BinaryQuartic.map_J_ring] at hJ
  have hI' := Ideal.Quotient.eq.mp hI
  have hJ' := Ideal.Quotient.eq.mp hJ
  change localValuation v (((f.integralLift v hf).I:LocalField v)-((h.integralLift v hh).I:LocalField v))≤_ at hI'
  change localValuation v (((f.integralLift v hf).J:LocalField v)-((h.integralLift v hh).J:LocalField v))≤_ at hJ'
  have ha : ((f.integralLift v hf).I:LocalField v)=f.I := by
    change (LocalIntegers v).subtype (f.integralLift v hf).I=f.I
    rw [←BinaryQuartic.map_I_ring,BinaryQuartic.integralLift_map]
  have hb : ((h.integralLift v hh).I:LocalField v)=h.I := by
    change (LocalIntegers v).subtype (h.integralLift v hh).I=h.I
    rw [←BinaryQuartic.map_I_ring,BinaryQuartic.integralLift_map]
  have hc : ((f.integralLift v hf).J:LocalField v)=f.J := by
    change (LocalIntegers v).subtype (f.integralLift v hf).J=f.J
    rw [←BinaryQuartic.map_J_ring,BinaryQuartic.integralLift_map]
  have hd : ((h.integralLift v hh).J:LocalField v)=h.J := by
    change (LocalIntegers v).subtype (h.integralLift v hh).J=h.J
    rw [←BinaryQuartic.map_J_ring,BinaryQuartic.integralLift_map]
  rw [ha,hb] at hI'
  rw [hc,hd] at hJ'
  exact ⟨hI',hJ'⟩


end SelmerRank
