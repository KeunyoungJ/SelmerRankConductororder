import SelmerRank.CubicCartanBound

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

/-- If the raw discriminant order is zero or one, an integral arrival is
already a scalar times a local integral invertible matrix. -/
theorem cubicCartan_low_disc (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v ≠ 0)
    (hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ 1)
    (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : g.det ≠ 0)
    (hfg : (f.transform g).IsLocalIntegral v) :
    localProjectiveMatrixRel v 1 g := by
  obtain ⟨z,hz,k,hm,h0,U,V,hU,hV,hg'⟩ := localMatrix_cartan (n:=2) v g hg
  let f' := f.transform U
  have hf' : f'.IsLocalIntegral v := f.transform_localGL_integral v hf U hU
  have hd' : f'.discriminant v≠0 := (hInv f U (localGL_det_ne_zero v hU)).trans_ne hd
  have hD : (f'.transform (localCartanDiagonal v k)).IsLocalIntegral v := by
    have hs : z • (U*localCartanDiagonal v k*V)=(z • (1:Matrix (Fin 3) (Fin 3) (LocalField v)))*
        (U*localCartanDiagonal v k*V) := by rw [Matrix.smul_mul,Matrix.one_mul]
    rw [hg',hs,← TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ z hz,
      ← TernaryCubic.transform_mul,← TernaryCubic.transform_mul] at hfg
    exact (TernaryCubic.transform_localGL_integral_iff v _ V hV).mp hfg
  have he : ternaryCubicDiscriminant (f'.localIntegralCoeffs v hf')=
      ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) := by
    apply Subtype.ext
    rw [f'.localIntegralDiscriminant_map v hf',f.localIntegralDiscriminant_map v hf,hInv f U (localGL_det_ne_zero v hU)]
  have hk := cubicCartan_spread_le_order v hInv f' hf' hd' k h0 (hm (by decide)) hD
  rw [he] at hk
  have hk0 (i : Fin 3) : k i = 0 := by
    have h : k i ≤ k 2 := hm (Fin.le_last i)
    omega
  have hId : localCartanDiagonal v k = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [localCartanDiagonal,hk0,localUniformizerPow_zero]
    · simp [localCartanDiagonal,hij]
  refine ⟨z,hz,U*V,localGL_mul v hU hV,?_⟩
  rw [hg',hId,Matrix.mul_one,Matrix.one_mul]

theorem admissibleCubicCosets_low_disc_card (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v ≠ 0)
    (hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ 1) :
    Nat.card (admissibleCubicCosets v f) = 1 := by
  let q₀ : admissibleCubicCosets v f := ⟨Quotient.mk (localProjectiveMatrixSetoid v 3) 1,
    1,by simp,by rw [TernaryCubic.transform_one];exact hf,rfl⟩
  have he (q : admissibleCubicCosets v f) : q₀ = q := by
    obtain ⟨g,hg,hfg,hq⟩ := q.property
    apply Subtype.ext
    change Quotient.mk (localProjectiveMatrixSetoid v 3) 1 = q.val
    rw [←hq]
    exact Quotient.sound (cubicCartan_low_disc v hInv f hf hd hν g hg hfg)
  let : Subsingleton (admissibleCubicCosets v f) := ⟨fun a b=>(he a).symm.trans (he b)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨q₀⟩⟩

end SelmerRank
