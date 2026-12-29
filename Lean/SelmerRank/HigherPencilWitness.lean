import SelmerRank.HigherPencilBranch
import SelmerRank.HigherTransportRetained
import SelmerRank.HigherWindowActual

/-! On a transported section the actual four branch points carry
the doubled Kummer cocycle. The same holds for all rational translates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups NumberField
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized
attribute [local instance] QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K
variable (p : Pair K) (D : FourTranslation p)
    (hD : D.v = sectionFour (pencilBase p))
    (hγ : ∀ σ : GaloisAut K, D.γ σ = liftGroup σ.toRingHom)

include hD hγ in
theorem pencil_twist (c : TorsionCocycle (shortCurve p) 4)
    (t : GroupFour L) (ht : ∀ σ, D.γ σ t = t * (D.ρ ⟨c.val σ,c.torsion σ⟩).val)
    (σ : GaloisAut K) (P : GeometricTorsion (shortCurve p) 2) :
    (pencil_roots (pencilBase p) t (pencilBranch p D hD (cocycleAction (cocycleTwoOfFour c) σ P))).val =
      projectiveLineGaloisMap σ (pencil_roots (pencilBase p) t (pencilBranch p D hD P)).val := by
  let Q : GeometricTorsion (shortCurve p) 4 := ⟨c.val σ,c.torsion σ⟩
  let R : GeometricTorsion (shortCurve p) 2 := ⟨galoisPointMap (shortCurve p) σ P.val,
    by rw [←map_nsmul,P.property,map_zero]⟩
  change projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap t))
    (pencilBranch p D hD (cocycleAction (cocycleTwoOfFour c) σ P)).val =
      projectiveLineGaloisMap σ (projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap t))
        (pencilBranch p D hD P).val)
  rw [pencil_galois,←hγ,ht,pencil_value_mul,pencil_branch_galois p D hD hγ]
  rw [pencil_branch_shift p D hD Q R _ rfl]

include hD hγ in
theorem pencil_witness (hb : ∀ x, D.base x = algebraMap K L ∘ x)
    (c : TorsionCocycle (shortCurve p) 4) (hc : 2 • cocycleClass c ≠ 0)
    (x : Fin 20 → K) (hd : quadricDiscriminant x ≠ 0)
    (t : GroupFour L) (ht : Transporter D c x t) : WitnessFour x := by
  have hm : HigherRecord.resolvent (t • sectionFour (pencilBase p)) =
      (HigherRecord.resolvent x).map (algebraMap K L) := by
    rw [←hD,ht.1,hb]
    unfold HigherRecord.resolvent
    rw [show algebraMap K L ∘ x = (fun i => algebraMap K L (x i)) from rfl,
      quadricCoordinates_map,quadricResolventQuartic_map]
  let e := (pencilBranch p D hD).trans (pencil_roots (pencilBase p) t)
  let e' := e.trans ((Equiv.refl (ProjectiveLinePoint L)).subtypeEquiv
    (fun q => show q ∈ (HigherRecord.resolvent (t • sectionFour (pencilBase p))).projectiveRoots ↔
      q ∈ ((HigherRecord.resolvent x).map (algebraMap K L)).projectiveRoots by rw [hm]))
  refine ⟨hd,shortCurve p,c,hc,e',fun σ P => ?_⟩
  exact pencil_twist p D hD hγ c t ht.2 σ P


include hD hγ in
theorem pencil_exact (hb : ∀ x, D.base x = algebraMap K L ∘ x)
    (c : TorsionCocycle (shortCurve p) 4) (hc : 2 • cocycleClass c ≠ 0)
    (x : Fin 20 → K) (hx : regular (invFour x))
    (t : GroupFour L) (ht : Transporter D c x t) : exactFour x := by
  intro g
  exact pencil_witness p D hD hγ hb c hc _ (discr_four _ (by change regular (invFour ((WeilPairAction.four K).act g x)); rw [invFour_act]; exact hx))
    _ (transporter_smul D ht g)

theorem retained_exact_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (a : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (i : Retained hC 4 U a S b X Z) (D : FourTranslation i.1.val)
    (hD : D.v = sectionFour (pencilBase i.1.val))
    (hγ : ∀ σ : GaloisAut K, D.γ σ = liftGroup σ.toRingHom)
    (hb : ∀ x, D.base x = algebraMap K L ∘ x)
    (x : Fin 20 → K) (hx : invFour x 0 = i.1.val.val.1 ∧ invFour x 1 = i.1.val.val.2)
    (t : GroupFour L) (ht : Transporter D (retainedCocycle 4 hC U a S b X Z i) x t) :
    exactFour x :=
  pencil_exact _ D hD hγ hb _ (retained_nonzero 4 hC U a S b X Z i 2 (by decide)) x
    (by rw [regular,hx.1,hx.2]; exact i.1.val.property) t ht

end SelmerRank.HigherSiegel
