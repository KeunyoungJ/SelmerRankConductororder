import SelmerRank.TernaryCubicCartanBound
import SelmerRank.LocalProjectiveMatrixCoset

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- Fisher, The invariants of a genus one curve, Proc. LMS 97 (2008),
Theorem 4.4 and §7.2, p.27 of the author PDF. The determinant of
the six partial-derivative quadrics is a fixed nonzero scalar times
the invariant discriminant, also when the unscaled Hessian is used.
The determinant-normalized action is in the character-one subgroup. -/
def FisherCubicDiscriminantInvariant : Prop :=
  ∀ (f : TernaryCubic (LocalField v)) (g : Matrix (Fin 3) (Fin 3) (LocalField v)),
    g.det≠0→(f.transform g).discriminant v=f.discriminant v

def admissibleCubicCosets (f : TernaryCubic (LocalField v)) : Set (LocalProjectiveMatrixCoset v 3) :=
  {q | ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v),g.det≠0 ∧
      (f.transform g).IsLocalIntegral v ∧ Quotient.mk (localProjectiveMatrixSetoid v 3) g=q}

theorem cubicCartan_actual_denominator_bound (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v≠0)
    (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : g.det≠0) (hfg : (f.transform g).IsLocalIntegral v) :
    let ν := localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))
    ∃ z : LocalField v,z≠0 ∧ ∃ k : Fin 3→ℕ,Monotone k ∧ k 0=0 ∧ (∀ i,k i≤3*ν) ∧
      ∃ U V : Matrix (Fin 3) (Fin 3) (LocalField v),localGL v U ∧ localGL v V ∧
        g=z • (U*localCartanDiagonal v k*V) := by
  let ν := localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))
  obtain ⟨z,hz,k,hm,h0,U,V,hU,hV,hg'⟩ := localMatrix_cartan (n:=2) v g hg
  let f' := f.transform U
  have hf' : f'.IsLocalIntegral v := f.transform_localGL_integral v hf U hU
  have hd' : f'.discriminant v≠0 := by rw [hInv f U (localGL_det_ne_zero v hU)]; exact hd
  have hD : (f'.transform (localCartanDiagonal v k)).IsLocalIntegral v := by
    have hs : z • (U*localCartanDiagonal v k*V)=(z • (1:Matrix (Fin 3) (Fin 3) (LocalField v)))*
        (U*localCartanDiagonal v k*V) := by rw [Matrix.smul_mul,Matrix.one_mul]
    rw [hg',hs,← TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ z hz,
      ← TernaryCubic.transform_mul,← TernaryCubic.transform_mul] at hfg
    exact (TernaryCubic.transform_localGL_integral_iff v _ V hV).mp hfg
  have hν : ternaryCubicDiscriminant (f'.localIntegralCoeffs v hf')=
      ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) := by
    apply Subtype.ext
    rw [f'.localIntegralDiscriminant_map v hf',f.localIntegralDiscriminant_map v hf,hInv f U (localGL_det_ne_zero v hU)]
  have hb := cubicCartan_denominator_bound v f' hf' hd' k hm h0 hD
  dsimp only at hb
  rw [hν] at hb
  exact ⟨z,hz,k,hm,h0,fun i=>(hm (Fin.le_last i)).trans hb.2,U,V,hU,hV,hg'⟩

theorem admissibleCubicCosets_bound (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v≠0) :
    let ν := localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))
    Finite (admissibleCubicCosets v f) ∧
      Nat.card (admissibleCubicCosets v f)≤v.asIdeal.absNorm^(36*ν) := by
  let ν := localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))
  let S := admissibleCubicCosets v f
  let T := boundedLocalProjectiveMatrixCosets v 3 (3*ν)
  have hsub : S⊆T := by
    intro q hq
    obtain ⟨g,hg,hfg,rfl⟩ := hq
    obtain ⟨z,hz,k,hm,h0,hk,U,V,hU,hV,hg'⟩ := cubicCartan_actual_denominator_bound v hInv f hf hd g hg hfg
    refine ⟨fun i=>⟨k i,Nat.lt_succ_of_le (hk i)⟩,U,hU,?_⟩
    apply Quotient.sound
    exact ⟨z,hz,V,hV,hg'⟩
  obtain ⟨hfin,hcount⟩ := boundedLocalProjectiveMatrixCosets_card v 3 (3*ν)
  let := hfin
  let e : S→T := fun q=>⟨q.val,hsub q.property⟩
  have hinj : Function.Injective e := fun a b h=>Subtype.ext (congrArg (fun q : T=>q.val) h)
  let : Finite S := Finite.of_injective e hinj
  refine ⟨inferInstance,(Nat.card_le_card_of_injective e hinj).trans ?_⟩
  simpa only [show (3+3*3)*(3*ν)=36*ν by omega] using hcount

theorem admissibleCubicCosets_good_card (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v≠0)
    (hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))=0) :
    Nat.card (admissibleCubicCosets v f)=1 := by
  obtain ⟨hfin,hcount⟩ := admissibleCubicCosets_bound v hInv f hf hd
  let := hfin
  let : Nonempty (admissibleCubicCosets v f) :=
    ⟨⟨Quotient.mk (localProjectiveMatrixSetoid v 3) 1,⟨1,by simp,by simpa only [TernaryCubic.transform_one] using hf,rfl⟩⟩⟩
  rw [hν,mul_zero,pow_zero] at hcount
  exact le_antisymm hcount Nat.card_pos

end SelmerRank
