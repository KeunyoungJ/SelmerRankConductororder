import SelmerRank.CubicEigenframe
import SelmerRank.CubicWeakApproximation
import SelmerRank.CubicSimpleRoots

/-! Selection of an eigenframe whose Galois permutation is trivial
on the local groups above three. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
noncomputable section
open NumberField Matrix
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
open CubicAdjointDescent CubicEigenframe CubicSimpleRoots CubicDescent
open CubicRational (gal)

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)

section Change
variable {M : Type} [Field M] [Algebra K M]
local notation "Λ" => AlgebraicClosure M

namespace CubicEigenplaces

theorem change_base (i : Ω →ₐ[K] Λ) (p : Polynomial K) :
    (p.map (algebraMap K Ω)).map i.toRingHom =
      (p.map (algebraMap K M)).map (algebraMap M Λ) := by
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  ext r
  exact (i.commutes r).trans (IsScalarTower.algebraMap_apply K M Λ r)

theorem roots_global (i : Ω →ₐ[K] Λ) (p : Polynomial K) (hp : p.Monic)
    (h : ThreeRoots (p.map (algebraMap K M))) : ThreeRoots (p.map (algebraMap K Ω)) := by
  obtain ⟨x,hi,hx⟩ := h
  have he (j : Fin 3) : ((p.map (algebraMap K Ω)).map i.toRingHom).IsRoot (algebraMap M Λ (x j)) := by
    rw [change_base]
    exact (hx j).map _
  have hr (j : Fin 3) : ∃ y : Ω, i y = algebraMap M Λ (x j) :=
    (IsAlgClosed.splits _).mem_range_of_isRoot (hp.map _).ne_zero (he j)
  choose y hy using hr
  refine ⟨y,?_,?_⟩
  · intro j k h
    exact hi ((algebraMap M Λ).injective ((hy j).symm.trans ((congrArg i h).trans (hy k))))
  · intro j
    have hj := he j
    rw [←hy,Polynomial.IsRoot.def,Polynomial.eval_map] at hj
    change Polynomial.eval₂ i.toRingHom (i.toRingHom (y j)) _ = _ at hj
    rw [Polynomial.eval₂_at_apply,map_eq_zero] at hj
    exact hj

end CubicEigenplaces

theorem CubicEigenframe.Frame.local_ker {a : Γ → G} {X : Mat Ω} {p : Polynomial K}
    (F : Frame a X p) (i : Ω →ₐ[K] Λ) (h : ThreeRoots (p.map (algebraMap K M)))
    (σ : GaloisAut M) : F.ρ (restriction i σ) = 1 := by
  obtain ⟨x,hi,hx⟩ := h
  let y := fun j => algebraMap M Λ (x j)
  let q := (p.map (algebraMap K M)).map (algebraMap M Λ)
  have hd : q.natDegree = 3 := by
    unfold q
    rw [Polynomial.map_map,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), F.degree]
  have hy (j) : q.IsRoot (y j) := (hx j).map _
  apply Equiv.ext
  intro j
  have hr : q.IsRoot (i (F.root j)) := by
    unfold q
    rw [←CubicEigenplaces.change_base i, F.charpoly]
    exact (F.isRoot j).map i.toRingHom
  obtain ⟨k,hk⟩ := exhaustive q hd y ((algebraMap M Λ).injective.comp hi) hy hr
  apply F.inj
  apply i.injective
  change i (F.root (F.ρ (restriction i σ) j)) = i (F.root j)
  rw [←F.perm,restriction_commutes,←hk]
  exact σ.commutes _

end Change

namespace CubicEigenplaces
variable [NumberField K]

theorem exists_frame (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ))
    (hs : ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal → SplitAt (finitePlaceEmbedding v) a) :
    ∃ (X : Mat Ω) (p : Polynomial K), Nonempty (Frame a X p) ∧
      ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal → ThreeRoots (p.map (algebraMap K (LocalField v))) := by
  obtain ⟨X,p,hX,hp,hd,he,hr⟩ := CubicWeakApproximation.charpoly_approx a hl ha
    (aboveThree K) (fun v => hs v.val ((mem_aboveThree v.val).mp v.property))
    (fun _ => target _) (fun _ => ThreeRoots) (fun v => near_target_aboveThree v.val v.property)
  obtain ⟨v,hv⟩ := aboveThree_nonempty K
  obtain ⟨x,hi,hx⟩ := roots_global (finitePlaceEmbedding v) p hp (hr ⟨v,hv⟩)
  exact ⟨X,p,CubicEigenframe.exists_frame hX hp hd he x hi (he ▸ hx),
    fun w hw => hr ⟨w,(mem_aboveThree w).mpr hw⟩⟩

theorem selmer_frame (q : Pair K) (c : TorsionCocycle (shortCurve q) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve q) 3) :
    ∃ (X : Mat Ω) (p : Polynomial K) (F : Frame (projectiveCocycle (shortCurve q) c) X p),
      ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal →
        ∀ σ : GaloisAut (LocalField v), F.ρ (restriction (finitePlaceEmbedding v) σ) = 1 := by
  obtain ⟨X,p,⟨F⟩,hr⟩ := exists_frame _ (projectiveCocycle_lc _ c) (projectiveCocycle_mul _ c)
    (fun v _ => (locallySplit_of_selmer q c hc).1 v)
  exact ⟨X,p,F,fun v hv => F.local_ker _ (hr v hv)⟩

end CubicEigenplaces
end SelmerRank
