import SelmerRank.QuarticFiniteFieldSolubility
import SelmerRank.QuarticSolubilityPrecision

set_option autoImplicit false
set_option maxHeartbeats 225000
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem BinaryQuartic.translate_map {R S : Type} [CommRing R] [CommRing S]
    (f : BinaryQuartic R) (ψ : R →+* S) (b : R) :
    (f.translate b).map ψ = (f.map ψ).translate (ψ b) := by
  simp only [BinaryQuartic.translate,BinaryQuartic.map_substitute,map_one,map_zero]

theorem quartic_local_translate (f : BinaryQuartic A) (b : A)
    (hs : quarticLocalSoluble ((f.translate b).map (LocalIntegers v).subtype)) :
    quarticLocalSoluble (f.map (LocalIntegers v).subtype) := by
  rw [BinaryQuartic.translate_map,BinaryQuartic.translate_eq_transform] at hs
  let g := GeneralLinearGroup.mkOfDetNeZero !![1,(LocalIntegers v).subtype b;0,1] (by simp [Matrix.det_fin_two_of])
  exact quarticLocalSoluble_transform (f.map (LocalIntegers v).subtype) g hs

theorem quartic_local_reverse (f : BinaryQuartic A)
    (hs : quarticLocalSoluble (f.reverse.map (LocalIntegers v).subtype)) : quarticLocalSoluble (f.map (LocalIntegers v).subtype) := by
  obtain ⟨x,y,w,hxy,hw⟩ := hs
  refine ⟨y,x,w,hxy.symm,?_⟩
  rw [←BinaryQuartic.reverse_eval]
  exact hw

theorem local_order_two_eq_zero (hv : (6:𝓞 K) ∉ v.asIdeal) : localNatOrder v 2 = 0 := by
  have h : localValuation v ((2:A):LocalField v)=1 := by
    change localValuation v ((LocalIntegers v).subtype 2) = 1
    rw [map_ofNat]
    exact (localTame_constants v hv).1
  unfold localNatOrder
  rw [h]
  simp

open MvPolynomial in
theorem local_residue_square_lift (hv : (6:𝓞 K) ∉ v.asIdeal) (a : A)
    (ha : φ a ≠ 0) (hs : IsSquare (φ a)) : ∃ w : LocalField v, w^2 = (LocalIntegers v).subtype a := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R:=A) r
  have hres : φ (b^2) = φ a := by rw [map_pow,hb,pow_two,←hr]
  have h₀ : φ b ≠ 0 := by
    intro hz
    rw [map_pow,hz,zero_pow (by decide)] at hres
    exact ha hres.symm
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 2
  have he (i : Fin 1) : a - eval (fun _ => b) (p i) ∈ localResidueIdeal v 1 := by
    simp only [p,map_pow,eval_X]
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,hres,sub_self]
  obtain ⟨y,_,hy⟩ := regularPolynomial_local_lift v p (fun _ => b) (fun _ => a) he (by
    rw [Matrix.det_fin_one]
    simpa [p] using mul_ne_zero (tameResidue_two_ne_zero v hv) h₀)
  have hy' : (y 0)^2 = a := by simpa [p] using hy 0
  exact ⟨(LocalIntegers v).subtype (y 0),by rw [← map_pow (LocalIntegers v).subtype,hy']⟩

theorem insoluble_affine_residue (hv : (6:𝓞 K) ∉ v.asIdeal) (f : BinaryQuartic A)
    (h : ¬quarticLocalSoluble (f.map (LocalIntegers v).subtype)) (x : k) :
    (((f.map φ).affinePolynomial.eval x ≠ 0) → ¬IsSquare ((f.map φ).affinePolynomial.eval x)) ∧
    (((f.map φ).affinePolynomial.eval x = 0) → (f.map φ).affinePolynomial.derivative.eval x = 0) := by
  obtain ⟨a,ha⟩ := IsLocalRing.residue_surjective (R:=A) x
  let g := f.translate a
  have hi : ¬quarticLocalSoluble (g.map (LocalIntegers v).subtype) := fun hs => h (quartic_local_translate v f a hs)
  rw [←ha,←BinaryQuartic.translate_a4,←BinaryQuartic.translate_a3,←BinaryQuartic.translate_map]
  change (φ g.a₄ ≠ 0 → ¬IsSquare (φ g.a₄)) ∧ (φ g.a₄ = 0 → φ g.a₃ = 0)
  constructor
  · intro hn hs
    obtain ⟨w,hw⟩ := local_residue_square_lift v hv g.a₄ hn hs
    exact hi ⟨0,1,w,Or.inr one_ne_zero,by rw [hw]; simp [BinaryQuartic.eval,BinaryQuartic.map]⟩
  · intro hz
    by_contra hn
    have h4 : g.a₄ ∈ localResidueIdeal v 1 := by
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      exact hz
    have h3 := (localResidue_nonzero_iff_valuation_one v g.a₃).mp hn
    apply hi
    apply quartic_strong_local_zero v (g.map (LocalIntegers v).subtype) ⟨g.a₀.property,g.a₁.property,g.a₂.property,g.a₃.property,g.a₄.property⟩
    change localValuation v (g.a₄:LocalField v) < localValuation v ((g.a₃:LocalField v)^2)
    rw [map_pow,h3,one_pow]
    exact (mem_localResidueIdeal v 1 g.a₄ |>.mp h4).trans_lt (residueThreshold_lt_one (by decide : 0<1))


theorem quartic_square_zero_mod_two (a : A) (ha : φ a = 0) :
    (Ideal.Quotient.mk (localResidueIdeal v 2) a)^2 = 0 := by
  rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
  rw [IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one] at ha
  rw [mem_localResidueIdeal] at ha ⊢
  change localValuation v ((a : LocalField v)^2) ≤ residueThreshold 2
  rw [map_pow,show residueThreshold 2 = residueThreshold 1 ^ 2 from (residueThreshold_pow 1 2).symm]
  exact pow_le_pow_left' ha 2

theorem quartic_low_disc_residue_ne (f : BinaryQuartic A)
    (hd : f.discInvariant ∉ localResidueIdeal v 2) : (f.map φ).affinePolynomial ≠ 0 := by
  intro h
  have h0 : φ f.a₀=0 := by
    have h' := congrArg (fun P : Polynomial k => P.coeff 4) h
    simpa [BinaryQuartic.map,BinaryQuartic.affinePolynomial,Polynomial.coeff_add,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h'
  have h1 : φ f.a₁=0 := by
    have h' := congrArg (fun P : Polynomial k => P.coeff 3) h
    simpa [BinaryQuartic.map,BinaryQuartic.affinePolynomial,Polynomial.coeff_add,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h'
  have h2 : φ f.a₂=0 := by
    have h' := congrArg (fun P : Polynomial k => P.coeff 2) h
    simpa [BinaryQuartic.map,BinaryQuartic.affinePolynomial,Polynomial.coeff_add,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h'
  have hi : φ f.I = 0 := by simp [BinaryQuartic.I,h0,h1,h2]
  have hj : φ f.J = 0 := by simp [BinaryQuartic.J,h0,h1,h2]
  apply hd
  rw [←Ideal.Quotient.eq_zero_iff_mem,BinaryQuartic.discInvariant,map_sub,map_mul,map_pow,map_pow,
    pow_succ _ 2,quartic_square_zero_mod_two v f.I hi,quartic_square_zero_mod_two v f.J hj]
  ring

theorem quartic_depressed_local_soluble (hv : (6:𝓞 K) ∉ v.asIdeal) (hq : 6 < Nat.card k)
    (f : BinaryQuartic A) (hd : f.discInvariant ∉ localResidueIdeal v 2)
    (ha : φ f.a₀ ≠ 0) (hb : f.a₁ = 0) : quarticLocalSoluble (f.map (LocalIntegers v).subtype) := by
  by_contra hn
  let : Fintype k := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hq
  have h2 := tameResidue_two_ne_zero v hv
  have hchar : ringChar k ≠ 2 := by
    intro he
    have he' := CharP.cast_eq_zero k (ringChar k)
    rw [he] at he'
    exact h2 (by simpa using he')
  have hdiv := nonsquare_quartic_dvd hchar hq _ (f.map φ).affinePolynomial_degree_le
    (fun x => (insoluble_affine_residue v hv f hn x).1)
    (fun x => (insoluble_affine_residue v hv f hn x).2)
  obtain ⟨hd',he'⟩ := quartic_depressed_of_dvd (f.map φ) h2 ha
    (by simp [BinaryQuartic.map,hb]) hdiv
  have he : φ (f.a₂^2-4*f.a₀*f.a₄) = 0 := by
    rw [map_sub,map_pow,map_mul,map_mul,map_ofNat]
    exact he'
  apply hd
  rw [← Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant]
  apply disc_invariant_of_depressed_square
  · simp [BinaryQuartic.map,hb]
  · exact quartic_square_zero_mod_two v f.a₃ hd'
  · have hs := quartic_square_zero_mod_two v _ he
    rw [map_sub,map_pow,map_mul,map_mul,map_ofNat] at hs
    exact hs

theorem quartic_unit_lead_soluble (hv : (6:𝓞 K) ∉ v.asIdeal) (hq : 6 < Nat.card k)
    (f : BinaryQuartic A) (hd : f.discInvariant ∉ localResidueIdeal v 2)
    (ha : φ f.a₀ ≠ 0) : quarticLocalSoluble (f.map (LocalIntegers v).subtype) := by
  have h4 : (4:k) ≠ 0 := by
    rw [show (4:k)=2^2 by ring]
    exact pow_ne_zero _ (tameResidue_two_ne_zero v hv)
  have hu : IsUnit (4*f.a₀) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [map_mul,map_ofNat]
    exact mul_ne_zero h4 ha)
  obtain ⟨b,hb⟩ := (show 4*f.a₀ ∣ -f.a₁ from hu.dvd)
  apply quartic_local_translate v f b
  apply quartic_depressed_local_soluble v hv hq
  · rwa [BinaryQuartic.translate_discInvariant]
  · simpa [BinaryQuartic.translate,BinaryQuartic.substitute] using ha
  · simp only [BinaryQuartic.translate,BinaryQuartic.substitute]
    linear_combination -hb

theorem quartic_integral_low_disc_soluble (hv : (6:𝓞 K) ∉ v.asIdeal) (hq : 6 < Nat.card k)
    (f : BinaryQuartic A) (hd : f.discInvariant ∉ localResidueIdeal v 2) :
    quarticLocalSoluble (f.map (LocalIntegers v).subtype) := by
  let : Fintype k := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hq
  have hx : ∃ x : k,(f.map φ).affinePolynomial.eval x ≠ 0 := by
    by_contra! h
    exact quartic_low_disc_residue_ne v f hd
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id h
        ((f.map φ).affinePolynomial_degree_le.trans_lt (lt_trans (by decide : 4 < 6) hq)))
  obtain ⟨x,hx⟩ := hx
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R:=A) x
  apply quartic_local_translate v f b
  apply quartic_local_reverse
  apply quartic_unit_lead_soluble v hv (by rwa [Nat.card_eq_fintype_card])
  · rwa [BinaryQuartic.reverse_discInvariant,BinaryQuartic.translate_discInvariant]
  · rw [←hb,←BinaryQuartic.translate_a4,←BinaryQuartic.translate_map] at hx
    exact hx

theorem quarticLocalSoluble_low_disc (hv : (6:𝓞 K) ∉ v.asIdeal) (hq : 6 < Nat.card k)
    (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discInvariant ≠ 0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant ≤ 1) : quarticLocalSoluble f := by
  have h : (f.integralLift v hf).discInvariant ∉ localResidueIdeal v 2 := by
    rw [localResidueIdeal_iff]
    exact not_or.mpr ⟨fun hz=>hd (by rw [←BinaryQuartic.integralLift_discInvariant v f hf,hz,
      ZeroMemClass.coe_zero]),by omega⟩
  exact quartic_integral_low_disc_soluble v hv hq (f.integralLift v hf) h

theorem quarticLocalSoluble_outside_smallPrimes (hv : v ∉ smallPrimes K 6)
    (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discInvariant ≠ 0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant ≤ 1) : quarticLocalSoluble f := by
  have hq : 6 < Nat.card k := by
    rw [localResidueField_card]
    exact lt_of_not_ge (fun h => hv (Or.inr h))
  exact quarticLocalSoluble_low_disc v (fun h => hv (Or.inl h)) hq f hf hd hν

theorem quarticLocalSoluble_uniform_precision (K : Type) [Field K] [NumberField K] :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (v : FinitePrime K) (f h : BinaryQuartic (LocalField v))
      (hf : f.IsLocalIntegral v) (_ : h.IsLocalIntegral v) (_ : f.discInvariant ≠ 0) (j : ℕ),
      C * (1 + localNatOrder v (f.integralLift v hf).discInvariant) ≤ j →
      f.LocalCongruent v h j → (quarticLocalSoluble f ↔ quarticLocalSoluble h) := by
  let S := (smallPrimes_finite K 6).toFinset
  let M := S.sup (fun p => localNatOrder p 2)
  refine ⟨1+2*M,by omega,?_⟩
  intro v f h hf hh hd j hj he
  have hm : localNatOrder v 2 ≤ M := by
    by_cases hv : v ∈ smallPrimes K 6
    · exact Finset.le_sup (f := fun p : FinitePrime K => localNatOrder p 2)
        ((smallPrimes_finite K 6).mem_toFinset.mpr hv)
    rw [local_order_two_eq_zero v (fun h => hv (Or.inl h))]
    exact Nat.zero_le _
  apply quarticLocalSoluble_iff_of_congruent v f h hf hh hd j _ he
  rw [add_mul,one_mul,mul_add,mul_one] at hj
  omega

end SelmerRank
