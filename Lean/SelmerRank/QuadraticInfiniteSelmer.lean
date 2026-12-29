import SelmerRank.QuadraticSelmerSum
import SelmerRank.InfiniteSelmer

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (ℓ : ℕ)
local notation "LQ" => QuadraticField d h
local notation "CW" => shortCurve p
local notation "CV" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d

def infiniteQuadraticRestrictionPositive [NumberField LQ] : InfiniteSelmer CW ℓ →ₗ[ℤ] InfiniteSelmer (CW⁄LQ) ℓ :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap CW ℓ)
    (fun j => (infiniteSelmerOf (CW⁄LQ) ℓ j).comp
      ((actualQuadraticSelmerSum d h p (ℓ^j)).toIntLinearMap.comp (LinearMap.inl ℤ _ _)))
    (by
      intro j k hj a
      change infiniteSelmerOf (CW⁄LQ) ℓ k
        (actualQuadraticSelmerSum d h p (ℓ^k) (selmerRaise (pow_dvd_pow ℓ hj) a,0)) =
          infiniteSelmerOf (CW⁄LQ) ℓ j (actualQuadraticSelmerSum d h p (ℓ^j) (a,0))
      rw [← map_zero (selmerRaise (W:=CV) (pow_dvd_pow ℓ hj)),actualQuadraticSelmerSum_raise]
      exact DirectLimit.Module.of_f (hij:=hj))

def infiniteQuadraticRestrictionNegative [NumberField LQ] : InfiniteSelmer CV ℓ →ₗ[ℤ] InfiniteSelmer (CW⁄LQ) ℓ :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap CV ℓ)
    (fun j => (infiniteSelmerOf (CW⁄LQ) ℓ j).comp
      ((actualQuadraticSelmerSum d h p (ℓ^j)).toIntLinearMap.comp (LinearMap.inr ℤ _ _)))
    (by
      intro j k hj a
      change infiniteSelmerOf (CW⁄LQ) ℓ k
        (actualQuadraticSelmerSum d h p (ℓ^k) (0,selmerRaise (pow_dvd_pow ℓ hj) a)) =
          infiniteSelmerOf (CW⁄LQ) ℓ j (actualQuadraticSelmerSum d h p (ℓ^j) (0,a))
      rw [← map_zero (selmerRaise (W:=CW) (pow_dvd_pow ℓ hj)),actualQuadraticSelmerSum_raise]
      exact DirectLimit.Module.of_f (hij:=hj))

def infiniteQuadraticSum [NumberField LQ] : InfiniteSelmer CW ℓ × InfiniteSelmer CV ℓ →ₗ[ℤ] InfiniteSelmer (CW⁄LQ) ℓ :=
  (infiniteQuadraticRestrictionPositive d h p ℓ).coprod (infiniteQuadraticRestrictionNegative d h p ℓ)

theorem infiniteQuadraticSum_of [NumberField LQ] (j : ℕ) (x : SelmerClasses CW (ℓ^j)) (y : SelmerClasses CV (ℓ^j)) :
    infiniteQuadraticSum d h p ℓ (infiniteSelmerOf CW ℓ j x,infiniteSelmerOf CV ℓ j y) =
      infiniteSelmerOf (CW⁄LQ) ℓ j (actualQuadraticSelmerSum d h p (ℓ^j) (x,y)) := by
  change infiniteSelmerOf (CW⁄LQ) ℓ j (actualQuadraticSelmerSum d h p (ℓ^j) (x,0)) +
    infiniteSelmerOf (CW⁄LQ) ℓ j (actualQuadraticSelmerSum d h p (ℓ^j) (0,y)) = _
  rw [← map_add,← map_add]
  congr 2
  simp

def infiniteQuadraticTrace [NumberField LQ] (τ : GaloisAut K) (hτ : bit χ τ=1) :
    InfiniteSelmer (CW⁄LQ) ℓ →ₗ[ℤ] InfiniteSelmer CW ℓ × InfiniteSelmer CV ℓ :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap (CW⁄LQ) ℓ)
    (fun j => ((infiniteSelmerOf CW ℓ j).prodMap (infiniteSelmerOf CV ℓ j)).comp
      (actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ).toIntLinearMap)
    (by
      intro j k hj x
      change (infiniteSelmerOf CW ℓ k (actualQuadraticSelmerTrace d h p (ℓ^k) τ hτ
          (selmerRaise (pow_dvd_pow ℓ hj) x)).1,
        infiniteSelmerOf CV ℓ k (actualQuadraticSelmerTrace d h p (ℓ^k) τ hτ
          (selmerRaise (pow_dvd_pow ℓ hj) x)).2) = _
      rw [actualQuadraticSelmerTrace_raise]
      apply Prod.ext <;> exact DirectLimit.Module.of_f (hij:=hj))

theorem infiniteQuadraticTrace_of [NumberField LQ] (τ : GaloisAut K) (hτ : bit χ τ=1) (j : ℕ)
    (x : SelmerClasses (CW⁄LQ) (ℓ^j)) :
    infiniteQuadraticTrace d h p ℓ τ hτ (infiniteSelmerOf (CW⁄LQ) ℓ j x) =
      (infiniteSelmerOf CW ℓ j (actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ x).1,
        infiniteSelmerOf CV ℓ j (actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ x).2) := rfl

theorem infiniteQuadraticSum_trace [NumberField LQ] (τ : GaloisAut K) (hτ : bit χ τ=1)
    (x : InfiniteSelmer (CW⁄LQ) ℓ) :
    infiniteQuadraticSum d h p ℓ (infiniteQuadraticTrace d h p ℓ τ hτ x) = 2 • x := by
  induction x using DirectLimit.induction with
  | _ j x =>
    change infiniteQuadraticSum d h p ℓ
      (infiniteQuadraticTrace d h p ℓ τ hτ (infiniteSelmerOf (CW⁄LQ) ℓ j x)) =
        2 • infiniteSelmerOf (CW⁄LQ) ℓ j x
    rw [infiniteQuadraticTrace_of,infiniteQuadraticSum_of]
    have he : ((actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ x).1,
        (actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ x).2) =
          actualQuadraticSelmerTrace d h p (ℓ^j) τ hτ x := Prod.eta _
    rw [he,actualQuadraticSelmerSum_trace,map_nsmul]

theorem infiniteQuadraticTrace_sum [NumberField LQ] (τ : GaloisAut K) (hτ : bit χ τ=1)
    (x : InfiniteSelmer CW ℓ × InfiniteSelmer CV ℓ) :
    infiniteQuadraticTrace d h p ℓ τ hτ (infiniteQuadraticSum d h p ℓ x) = 2 • x := by
  obtain ⟨x,y⟩ := x
  induction x using DirectLimit.induction with
  | _ j x =>
    induction y using DirectLimit.induction with
    | _ k y =>
      change infiniteQuadraticTrace d h p ℓ τ hτ (infiniteQuadraticSum d h p ℓ
        (infiniteSelmerOf CW ℓ j x,infiniteSelmerOf CV ℓ k y)) = 2 •
        (infiniteSelmerOf CW ℓ j x,infiniteSelmerOf CV ℓ k y)
      let n := max j k
      let hj : j ≤ n := le_max_left _ _
      let hk : k ≤ n := le_max_right _ _
      have hx : infiniteSelmerOf CW ℓ j x = infiniteSelmerOf CW ℓ n (selmerPowMap CW ℓ j n hj x) :=
        DirectLimit.Module.of_f.symm
      have hy : infiniteSelmerOf CV ℓ k y = infiniteSelmerOf CV ℓ n (selmerPowMap CV ℓ k n hk y) :=
        DirectLimit.Module.of_f.symm
      rw [hx,hy,infiniteQuadraticSum_of,infiniteQuadraticTrace_of,actualQuadraticSelmerTrace_sum]
      apply Prod.ext <;> exact map_nsmul _ _ _

end SelmerRank
