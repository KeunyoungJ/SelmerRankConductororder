import SelmerRank.HigherBetaAction
import SelmerRank.HigherProjectedDiscrepancy

/-! Transfer a twisted finite residue map to the real coordinate
lattice used by the projected discrepancy bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Filter
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
    (t : Data d K) (I : CubicWeilFinite.Ideals d K)

def realLattice : Submodule ℤ (Index d K → ℝ) :=
  ZLattice.comap ℝ (lattice I) (coords d K).symm.toLinearMap

instance realLattice_discrete : DiscreteTopology (realLattice I) := by unfold realLattice; infer_instance
instance realLattice_zlattice : IsZLattice ℝ (realLattice I) := by unfold realLattice; infer_instance

theorem realLattice_covolume :
    ZLattice.covolume (realLattice I) = ZLattice.covolume (lattice I) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space d K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space d K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin d => (volume : Measure (mixedSpace K)))
  have hmp : MeasurePreserving ((coords d K).toHomeomorph.toMeasurableEquiv) :=
    coords_measurePreserving
  rw [realLattice,ZLattice.covolume_comap _ _ _ hmp.symm]

def embedding : (Fin d → K) →+ (Index d K → ℝ) where
  toFun x := coords d K (fun i => mixedEmbedding K (x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [←map_add]
    congr 1
    funext i
    simp

theorem embedding_injective : Function.Injective (embedding (K:=K) (d:=d)) := by
  intro x y he
  have h : (fun i => mixedEmbedding K (x i))=(fun i => mixedEmbedding K (y i)) :=
    (coords d K).injective he
  exact funext fun i => mixedEmbedding_injective K (congrFun h i)

theorem realLattice_mem (z : Index d K → ℝ) :
    z ∈ realLattice I ↔ ∃ x : Fin d → K, (∀ i, x i ∈ (I i).val) ∧ embedding x = z := by
  change (coords d K).symm z ∈ lattice I ↔ _
  rw [lattice_mem]
  simp only [ContinuousLinearEquiv.eq_symm_apply]
  rfl

variable (hI : ∀ x : Fin d → K, (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
  (fun i => mixedEmbedding K (x i)) ∈ lattice I)

def coordinates : GlobalTwistedVectors (twist t) ≃ realLattice I :=
  let e := fun x : GlobalTwistedVectors (twist t) => (⟨embedding x.val,by
    change (coords d K).symm (coords d K (fun i => mixedEmbedding K (x.val i))) ∈ lattice I
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hI x.val).mp x.property⟩ : realLattice I)
  Equiv.ofBijective e ⟨fun x y h => Subtype.ext (embedding_injective (congrArg Subtype.val h)),by
    intro x
    obtain ⟨a,ha,he⟩ := (realLattice_mem I x.val).mp x.property
    exact ⟨⟨a,(hI a).mpr ((lattice_mem _ _).mpr ⟨a,ha,rfl⟩)⟩,Subtype.ext he⟩⟩

theorem coordinates_symm (x : realLattice I) :
    embedding ((coordinates t I hI).symm x).val = x.val :=
  congrArg Subtype.val ((coordinates t I hI).apply_symm_apply x)

theorem coordinates_add (x y : realLattice I) :
    ((coordinates t I hI).symm (x+y)).val =
      ((coordinates t I hI).symm x).val + ((coordinates t I hI).symm y).val := by
  apply embedding_injective
  rw [map_add embedding,coordinates_symm,coordinates_symm,coordinates_symm]
  rfl

variable (S : Finset (FinitePrime K)) (n : S → ℕ)

def residue : realLattice I →+ TwistedResidueTuple S n d where
  toFun x := twistedGlobalResidue (twist t) S n ((coordinates t I hI).symm x)
  map_zero' := by
    have he : ((coordinates t I hI).symm 0).val=0 := embedding_injective
      ((coordinates_symm t I hI 0).trans (map_zero embedding).symm)
    funext v i
    let y := (twistedVectorEquiv (twist t)).symm
      (twistedDiagonal _ ((coordinates t I hI).symm 0)) v.val i
    have hy : y = 0 := by
      apply Subtype.ext
      change twist t v.val
        (fun j => algebraMap K (LocalField v.val) (((coordinates t I hI).symm 0).val j)) i = 0
      simp [he,show (fun _ : Fin d => (0:LocalField v.val))=0 from rfl]
    change Ideal.Quotient.mk (localResidueIdeal v.val (n v)) y = 0
    rw [hy,map_zero]
  map_add' x y := by
    funext v i
    let z (u : realLattice I) := (twistedVectorEquiv (twist t)).symm
      (twistedDiagonal _ ((coordinates t I hI).symm u)) v.val i
    have hz : z (x+y)=z x + z y := by
      apply Subtype.ext
      let p (u : realLattice I) := fun j =>
        algebraMap K (LocalField v.val) (((coordinates t I hI).symm u).val j)
      have he : p (x+y)=p x+p y := by
        funext j
        simp [p,coordinates_add]
      change twist t v.val (p (x+y)) i = twist t v.val (p x) i+twist t v.val (p y) i
      rw [he,map_add]
      rfl
    let π := Ideal.Quotient.mk (localResidueIdeal v.val (n v))
    change π (z (x+y))=π (z x)+π (z y)
    rw [hz,map_add]

theorem residue_surjective (ht : ∀ᶠ v in cofinite, t v = 1) :
    Function.Surjective (residue t I hI S n) :=
  (twist_surjective t ht S n).comp (coordinates t I hI).symm.surjective

include hI in
theorem residue_bound (hBW : BarroeroWidmerProjectionInput) (ht : ∀ᶠ v in cofinite, t v = 1)
    (hvol : ZLattice.covolume (lattice I) = ZLattice.covolume (mixedEmbedding.integerLattice K)^d)
    (R : ℝ) (hR : 1 ≤ R) {e : ℕ} (he : 0 < e) (hde : 6*d = 5*e)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index d K → ℝ)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n d)
      (p : P) (Z ε : ℝ), 1 ≤ Z → 0 ≤ ε → 5*d*ε ≤ 1/(2*(Module.finrank ℚ K:ℝ)) →
      (∀ x, (∃ w, F ((p,x),w)) → ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      let U := {x | ∃ w, F ((p,x),w)}
      |(Nat.card {x : GlobalTwistedVectors (twist t) //
          twistedGlobalResidue (twist t) S n x = r ∧ embedding x.val ∈ U}:ℝ) -
        volume.real U / (ZLattice.covolume (mixedEmbedding.integerLattice K)^d) *
        (twistedVectorLaw (twist t)).real (twistedResidue (twist t) S n ⁻¹' {r})| ≤
          C * Z^(5/6-κ e (Module.finrank ℚ K)) := by
  have hd : 0 < d := by omega
  let : Nonempty (Index d K) := Fin.pos_iff_nonempty.mp (Nat.mul_pos hd Module.finrank_pos)
  obtain ⟨C,hC,h⟩ := residue_discrepancy hBW (ι:=Index d K) (by simp [Index]) he
    (Module.finrank_pos (R:=ℚ) (M:=K)) hde (realLattice I) R hR F hF
  refine ⟨C,hC,?_⟩
  intro S n r p Z ε hz hε hs hbox U
  let := twistedResidueTuple_finite S n d
  have h' := h _ (residue t I hI S n) (residue_surjective t I hI S n ht) r p Z ε hz hε hs hbox
  rw [realLattice_covolume,hvol] at h'
  rw [twistedResidue_mass_eq_card_inv]
  have hc : Nat.card {x : GlobalTwistedVectors (twist t) //
      twistedGlobalResidue (twist t) S n x = r ∧ embedding x.val ∈ U} =
      Nat.card {x : realLattice I // residue t I hI S n x = r ∧ x.val ∈ U} := by
    apply Nat.card_congr
    refine (coordinates t I hI).subtypeEquiv ?_
    intro x
    change _ ↔ twistedGlobalResidue (twist t) S n
      ((coordinates t I hI).symm (coordinates t I hI x)) = r ∧ embedding x.val ∈ U
    rw [Equiv.symm_apply_apply]
  rw [hc]
  exact h'

end SelmerRank.HigherRecord
