import SelmerRank.CubicAdjointDescent
import SelmerRank.FinitePlaceVectorApproximation
import Mathlib.Topology.Instances.Matrix

/-! Simultaneous approximation in the local matrix bases of a
locally split PGL₃ cocycle. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
open NumberField Filter Matrix Module
open scoped Classical NumberField Topology MatrixGroups

namespace SelmerRank.CubicWeakApproximation
variable {K : Type} [Field K] [NumberField K]

theorem tendsto_of_precision (v : FinitePrime K) (x : ℕ → LocalField v)
    (z : LocalField v) (h : ∀ n : ℕ, localValuation v (x n - z) ≤ residueThreshold n) :
    Tendsto x atTop (𝓝 z) := by
  rw [← tendsto_sub_nhds_zero_iff,
    (Valued.hasBasis_nhds_zero (LocalField v) (WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro γ _
  let val := localValuation v
  let r := MonoidWithZeroHom.ValueGroup₀.embedding (f:=val.toMonoidWithZeroHom) γ.val
  have hr : r ≠ 0 := (map_ne_zero _).mpr γ.ne_zero
  obtain ⟨N,hN⟩ := exists_nat_gt (-r.log)
  filter_upwards [eventually_ge_atTop N] with n hn
  change (Valued.v : Valuation (LocalField v) (WithZero (Multiplicative ℤ))).restrict (x n-z) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  refine (h n).trans_lt ?_
  change residueThreshold n < r
  rw [residueThreshold,← WithZero.exp_log hr,WithZero.exp_lt_exp]
  omega

theorem weak_approx (S : Finset (FinitePrime K)) (d : ℕ)
    (z : ∀ v : S, Fin d → LocalField v.val)
    (P : ∀ v : S, (Fin d → LocalField v.val) → Prop)
    (hP : ∀ v : S, ∀ᶠ c in 𝓝 (z v), P v c) :
    ∃ c : Fin d → K, ∀ v : S, P v (fun j => algebraMap K (LocalField v.val) (c j)) := by
  choose x _ hx using fun n : ℕ => finitePlaceVector_approximation S d (fun _ => n) z
  have ht (v : S) :
      Tendsto (fun n => fun j => algebraMap K (LocalField v.val) (x n j))
        atTop (𝓝 (z v)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_of_precision v.val _ _ (fun n => hx n v j)
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr fun v => (ht v).eventually (hP v)).exists
  exact ⟨x n,hn⟩

theorem matrix_approx (S : Finset (FinitePrime K))
    (Y : ∀ v : S, Basis (Fin 9) (LocalField v.val) (CubicAdjointDescent.Mat (LocalField v.val)))
    (T : ∀ v : S, CubicAdjointDescent.Mat (LocalField v.val))
    (P : ∀ v : S, CubicAdjointDescent.Mat (LocalField v.val) → Prop)
    (hP : ∀ v : S, ∀ᶠ z in 𝓝 (T v), P v z) :
    ∃ c : Fin 9 → K, ∀ v : S, P v (CubicAdjointDescent.combine (Y v)
      (algebraMap K (LocalField v.val)) c) := by
  apply weak_approx S 9 (fun v => (Y v).equivFun (T v))
    (fun v c => P v (∑ j, c j • Y v j))
  intro v
  have hcont : Continuous (fun c : Fin 9 → LocalField v.val => ∑ j, c j • Y v j) :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)
  have ht := hcont.tendsto ((Y v).equivFun (T v))
  rw [Basis.sum_equivFun] at ht
  exact ht.eventually (hP v)

open CubicAdjointDescent CubicDescent
open CubicRational (gal)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)

/-- A single globally fixed matrix satisfies independent open conditions
in any finite collection of local splittings. -/
theorem fixed_approx (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) (S : Finset (FinitePrime K))
    (hs : ∀ v : S, SplitAt (finitePlaceEmbedding v.val) a)
    (T : ∀ v : S, Mat (LocalField v.val))
    (P : ∀ v : S, Mat (LocalField v.val) → Prop)
    (hP : ∀ v : S, ∀ᶠ z in 𝓝 (T v), P v z) :
    ∃ X : Mat Ω, Fixed a X ∧ ∀ v : S, ∃ (Z : Mat (LocalField v.val))
      (g : PGL(Fin 3,AlgebraicClosure (LocalField v.val))), P v Z ∧
      Z.map (algebraMap _ _) = adj g (X.map (finitePlaceEmbedding v.val).toRingHom) := by
  obtain ⟨B,hB⟩ := fixed_basis a hl ha
  choose g hg using hs
  have hy (v : S) : ∃ Y : Basis (Fin 9) (LocalField v.val) (Mat (LocalField v.val)),
      ∀ j, (Y j).map (algebraMap _ _) = adj (g v)
        ((B j).map (finitePlaceEmbedding v.val).toRingHom) := by
    let : CharZero (LocalField v.val) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    exact local_basis (finitePlaceEmbedding v.val) a (g v) (hg v) B hB
  choose Y hY using hy
  obtain ⟨c,hc⟩ := matrix_approx S Y T P hP
  refine ⟨combine B (algebraMap K Ω) c, fixed_combine a B hB c,?_⟩
  intro v
  exact ⟨_,g v,hc v,local_combine (finitePlaceEmbedding v.val) (g v) B (Y v) (hY v) c⟩

theorem charpoly_approx (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) (S : Finset (FinitePrime K))
    (hs : ∀ v : S, SplitAt (finitePlaceEmbedding v.val) a)
    (T : ∀ v : S, Mat (LocalField v.val))
    (P : ∀ v : S, Polynomial (LocalField v.val) → Prop)
    (hP : ∀ v : S, ∀ᶠ z in 𝓝 (T v), P v z.charpoly) :
    ∃ (X : Mat Ω) (p : Polynomial K), Fixed a X ∧ p.Monic ∧ p.natDegree = 3 ∧
      p.map (algebraMap K Ω) = X.charpoly ∧
      ∀ v : S, P v (p.map (algebraMap K (LocalField v.val))) := by
  obtain ⟨X,hX,hz⟩ := fixed_approx a hl ha S hs T (fun v z => P v z.charpoly) hP
  obtain ⟨p,hp,hd,he⟩ := fixed_charpoly hX
  refine ⟨X,p,hX,hp,hd,he,?_⟩
  intro v
  obtain ⟨Z,g,hZ,hg⟩ := hz v
  rw [local_charpoly (finitePlaceEmbedding v.val) g he hg]
  exact hZ

end SelmerRank.CubicWeakApproximation
