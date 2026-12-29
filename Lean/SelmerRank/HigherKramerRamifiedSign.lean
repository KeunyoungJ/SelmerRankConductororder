import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.LocalOppositeSigns

/-! The remaining ramified good-reduction obligation is the twisted
sign formula. Its norm dimension is computed by the residue two-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

def RamifiedGoodSign : Prop :=
  ∀ (v : FinitePrime K) (d : Kˣ), ¬ (2:ℤ) ∣ ordPrime K v d →
    ∀ (p : LocalIntegers v × LocalIntegers v), (6:𝓞 K) ∉ v.asIdeal →
      localValuation v (localEquation v p).Δ = 1 →
      R.bit v (localTwistEquation v d p) + normBit (finiteUnitsMap v d) (-1*localDiscUnit v p) =
        (Nat.log 2 (Nat.card {P : (residueShortCurve v p).toAffine.Point // P+P = 0}) : ZMod 2)

theorem kramer_ramified_sign (h : RamifiedGoodSign R) : KramerTunnellGoodInput R := by
  intro v d hodd p n hv hgood hc
  have h₀ := kramer_unit_root v R _ (localEquation_integral v p) hgood
  have h₁ := goodRamifiedNorm_card (good_ramified_direct K) v d hodd p hv hgood
  rw [hc] at h₁
  rw [h₀,add_zero,h v d hodd p hv hgood,←h₁,Nat.log_pow (by decide : 1 < 2)]

theorem kramer_ramified_sign_of_local (h : KramerTunnellGoodInput R) : RamifiedGoodSign R := by
  intro v d hodd p hv hgood
  have h₀ := kramer_unit_root v R _ (localEquation_integral v p) hgood
  have hc := goodRamifiedNorm_card (good_ramified_direct K) v d hodd p hv hgood
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let hd := odd_order_local_nonsquare v d hodd
  let M := localEquation v p
  have hfinite : Finite (ellipticNormQuotient v d hodd p) := by
    let : Finite (residueShortCurve v p).toAffine.Point := finitePoints_of_finite _
    apply Nat.finite_of_card_ne_zero
    rw [hc]
    let : Nonempty {P : (residueShortCurve v p).toAffine.Point // P+P = 0} := ⟨⟨0,zero_add _⟩⟩
    exact Nat.card_pos.ne'
  let : Finite (quadraticNormQuotient (finiteUnitsMap v d) hd M) := hfinite
  have hn := prime_module_card 2 (quadraticNormQuotient_two_kills (finiteUnitsMap v d) hd M)
  have hd' : Nat.card (ellipticNormQuotient v d hodd p) = 2 ^ quadraticNormDimension (finiteUnitsMap v d) hd M := hn
  have he := h v d hodd p _ hv hgood hd'
  rw [h₀,add_zero] at he
  rw [←hc,hd',Nat.log_pow (by decide : 1 < 2)]
  exact he

end SelmerRank.HigherRecord

