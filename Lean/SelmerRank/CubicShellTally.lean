import SelmerRank.CubicSolubleOrbit
import SelmerRank.CubicShellHaar

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction MeasureTheory
open scoped Classical MatrixGroups NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K]

abbrev CubicBodyIndex (T : Finset (Pair K)) (q : CubicAdelicClass K) :=
  Σ p : T, Σ o : CubicSolubleOrbits p.val, CubicBetaIntegralPoint q o.out.val

def cubicBodyPointOf (T : Finset (Pair K)) (q : CubicAdelicClass K)
    (i : CubicBodyIndex T q) : CubicBodyPoint q := ⟨i.2.2.val,i.2.2.property.2⟩

theorem cubicBodyPointOf_injective (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (T : Finset (Pair K)) (q : CubicAdelicClass K) :
    Function.Injective (cubicBodyPointOf T q) := by
  rintro ⟨⟨p,hp⟩,o,⟨x,hx,hxi⟩⟩ ⟨⟨p',hp'⟩,o',⟨x',hx',hxi'⟩⟩ he
  have ex : x = x' := congrArg Subtype.val he
  subst x'
  obtain ⟨_,h₁,_⟩ := cubicSolubleOrbit_invariants hInv o.out x hx
  obtain ⟨_,h₂,_⟩ := cubicSolubleOrbit_invariants hInv o'.out x hx'
  have ep : p = p' := h₁.symm.trans h₂
  subst p'
  have eo := cubicSolubleOrbit_injective o o' x hx hx'
  subst o'
  rfl

theorem cubicBodyPointOf_range (T : Finset (Pair K)) (q : CubicAdelicClass K)
    (x : CubicBodyPoint q) (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (hp : cubicNormalizedPair x.val hd ∈ T) (hs : ∀ v, (cubicAdelicModel x.val v).HasPoint) :
    x ∈ Set.range (cubicBodyPointOf T q) := by
  let p := cubicNormalizedPair x.val hd
  let f : CubicSolubleFiber p := ⟨x.val,hd,rfl,hs⟩
  let o : CubicSolubleOrbits p := Quotient.mk _ f
  have hx : x.val ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ o.out.val :=
    Quotient.exact (Quotient.out_eq o).symm
  exact ⟨⟨⟨p,hp⟩,o,⟨x.val,hx,x.property⟩⟩,rfl⟩

variable (a : IntegralContent K) (Z d : ℝ) (q : CubicAdelicClass K)

def cubicBodyArchWeight (g : CubicArchGroup K) (f : TernaryCubic K) : ℝ≥0∞ :=
  if hd : ternaryCubicDiscriminant f.coordinates ≠ 0 then
    let p := archPairOf (cubicNormalizedPair f hd)
    if quarticShellSlice a Z p then
      cubicArchWindowWeight (cubicShellSection p (cubicShellScale K Z)) (archEmbed f) g
        (cubicSmallWindow K d)
    else 0
  else 0

def cubicBodyGate (T : Finset (Pair K)) (U : Pair K → ℝ) (f : TernaryCubic K) : ℝ :=
  if hd : ternaryCubicDiscriminant f.coordinates ≠ 0 then
    if cubicNormalizedPair f hd ∈ T then U (cubicNormalizedPair f hd) else 0
  else 0

def cubicBodyTerm (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ)
    (x : CubicBodyPoint q) : ℝ≥0∞ :=
  ENNReal.ofReal (cubicBodyGate T U x.val) *
    (ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) *
      cubicBodyArchWeight a Z d g x.val)

def cubicBodyTally (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ≥0∞ :=
  ∑' x : CubicBodyPoint q, cubicBodyTerm a Z d q g T U x

def cubicBodyOrbitTally (g : CubicArchGroup K) {p : Pair K} (o : CubicSolubleOrbits p) : ℝ≥0∞ :=
  ∑' x : CubicBetaIntegralPoint q o.out.val,
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
      cubicArchWindowWeight (cubicShellSection (archPairOf p) (cubicShellScale K Z))
        (archEmbed x.val) g (cubicSmallWindow K d)

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
include hInv hs in
theorem cubicBodyTerm_support (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) :
    Function.support (cubicBodyTerm a Z d q g T U) ⊆ Set.range (cubicBodyPointOf T q) := by
  intro x hx
  change cubicBodyTerm a Z d q g T U x ≠ 0 at hx
  unfold cubicBodyTerm at hx
  have hfin : cubicFullVectorWeight a (cubicBodyVector q x) ≠ 0 :=
    fun he => hx (by rw [he,ENNReal.ofReal_zero,zero_mul,mul_zero])
  rw [cubicBodyGate] at hx
  split at hx
  · rename_i hd
    split at hx
    · rename_i hp
      rw [cubicBodyVector_weight hInv hs a q x hd] at hfin
      split at hfin
      · rename_i h
        exact cubicBodyPointOf_range T q x hd hp h.2
      · contradiction
    · simp at hx
  · simp at hx

include hInv hs in
theorem cubicBodyTally_eq (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ)
    (ht : ∀ p ∈ T, quarticShellSlice a Z (archPairOf p)) :
    cubicBodyTally a Z d q g T U =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        ∑' o : CubicSolubleOrbits p.val, cubicBodyOrbitTally a Z d q g o := by
  rw [cubicBodyTally,←(cubicBodyPointOf_injective hInv T q).tsum_eq
    (cubicBodyTerm_support a Z d q hInv hs g T U)]
  rw [ENNReal.tsum_sigma (fun p i => cubicBodyTerm a Z d q g T U (cubicBodyPointOf T q ⟨p,i⟩))]
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_sigma (fun o x => cubicBodyTerm a Z d q g T U (cubicBodyPointOf T q ⟨p,o,x⟩)),
    ←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  rw [cubicBodyOrbitTally,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  obtain ⟨hd,hp,_⟩ := cubicSolubleOrbit_invariants hInv o.out x.val x.property.1
  unfold cubicBodyTerm cubicBodyPointOf
  dsimp only
  rw [cubicBodyGate,dite_eq_left hd,hp,ite_eq_left p.property,
    cubicBodyArchWeight,dite_eq_left hd,hp,ite_eq_left (ht p.val p.property)]

end SelmerRank.CubicPoint
