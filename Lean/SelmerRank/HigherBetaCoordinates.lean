import SelmerRank.HigherWeilDomain
import SelmerRank.HigherWeilLattice
import SelmerRank.RepresentationTwistedResidues

/-! The integral beta lattice is a product of fractional ideals
for each diagonal action with determinant one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Matrix Filter MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open CubicWeilFinite HigherWeilLattice HigherWeilOrdinary HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
    (t : Data d K)

def twist (v : FinitePrime K) : LocalVectorChange v d :=
  ContinuousLinearEquiv.piCongrRight (fun i => ContinuousLinearEquiv.unitsEquivAut (LocalField v) (t v i))

theorem twist_apply (v : FinitePrime K) (x : Fin d → LocalField v) (i : Fin d) :
    twist t v x i = x i * (t v i).val := rfl

theorem twist_surjective (ht : ∀ᶠ v in cofinite, t v = 1)
    (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Function.Surjective (twistedGlobalResidue (twist t) S n) := by
  let T := eventually_cofinite.mp ht
  apply twistedGlobalResidue_surjective _ T.toFinset
  intro v hv x
  have he : t v = 1 := by by_contra h; exact hv (T.mem_toFinset.mpr h)
  funext i
  rw [twist_apply,he]
  simp

theorem frame_integral (I : CubicWeilFinite.Ideals d K) (h : Frame I t⁻¹)
    (i : Fin d) (x : K) :
    (∀ v, localValuation v (algebraMap K (LocalField v) x * (t v i).val) ≤ 1) ↔
      x ∈ (I i).val := by
  rw [fractionalIdeal_mem_iff_orders _ (I i).ne_zero]
  by_cases hx : x = 0
  · simp [hx]
  rw [or_iff_right hx]
  apply forall_congr'
  intro v
  have he := h.value v i
  rw [Pi.inv_apply,Pi.inv_apply,Units.val_inv_eq_inv_val,map_inv₀,WithZero.exp_neg,_root_.inv_inj] at he
  change localValuation v (algebraMap K (LocalField v) x * (t v i).val) ≤ 1 ↔ _
  rw [map_mul,localValuation_algebraMap_exp v hx,he,←WithZero.exp_add]
  exact (WithZero.exp_le_one_iff).trans (by omega)

theorem prod_one (I : CubicWeilFinite.Ideals d K) (h : Frame I t⁻¹)
    (hd : ∀ v, ∏ i, t v i = 1) : ∏ i, I i = 1 := by
  apply Units.ext
  apply fractionalIdeal_eq_of_counts (∏ i, I i).ne_zero (by simp)
  intro v
  rw [prod_count,Units.val_one,FractionalIdeal.count_one]
  have hv : ∏ i, localValuation v (t v i).val = 1 := by
    rw [←map_prod]
    have hu : (∏ i, (t v i).val) = (∏ i, t v i).val :=
      (map_prod (Units.coeHom (LocalField v)) (t v) Finset.univ).symm
    rw [hu,hd]
    simp
  have he (i) : localValuation v (t v i).val =
      WithZero.exp (FractionalIdeal.count K v (I i).val) := by
    have h' := h.value v i
    rw [Pi.inv_apply,Pi.inv_apply,Units.val_inv_eq_inv_val,map_inv₀,WithZero.exp_neg,_root_.inv_inj] at h'
    exact h'
  simp_rw [he] at hv
  apply WithZero.exp_injective
  rw [WithZero.exp_zero,←hv]
  generalize (Finset.univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,WithZero.exp_add,ih]

theorem lattice_exists (ht : ∀ᶠ v in cofinite, t v = 1) (hd : ∀ v, ∏ i, t v i = 1) :
    ∃ I : CubicWeilFinite.Ideals d K,
      (∀ x : Fin d → K, (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
        (fun i => mixedEmbedding K (x i)) ∈ lattice I) ∧
      ZLattice.covolume (lattice I) = ZLattice.covolume (mixedEmbedding.integerLattice K)^d := by
  obtain ⟨I,h⟩ := frame_exists t ht
  refine ⟨I,fun x => ?_,?_⟩
  · rw [lattice_mem]
    constructor
    · intro hx
      exact ⟨x,fun i => (frame_integral t I h i (x i)).mp (fun v => hx v i),rfl⟩
    · rintro ⟨y,hy,he⟩
      have hxy : y = x := funext (fun i => mixedEmbedding_injective K (congrFun he i))
      subst y
      exact fun v i => (frame_integral t I h i (x i)).mpr (hy i) v
  · rw [lattice_covolume]
    have hz := prod_norm I
    rw [prod_one t I h hd] at hz
    have hz' : CubicWeilFinite.norm (1 : IdealUnit K) = 1 := by simp [CubicWeilFinite.norm]
    rw [hz'] at hz
    exact (congrArg (fun a : ℝ => a*_) hz.symm).trans (one_mul _)

section Diagonal
variable {E : Type} [Field E]

def quadWeight (a : Fin 2 → Eˣ) (b : Fin 4 → Eˣ) (i : Fin 20) :=
  let j := quadricTorusIndex i
  a j.1 * b j.2.1 * b j.2.2

def pfWeight (a b : Fin 5 → Eˣ) (i : Fin 50) :=
  let j := pfaffianTorusIndex i
  a j.1 * b j.2.1 * b j.2.2

theorem prod_quad (a : Fin 2 → Eˣ) (b : Fin 4 → Eˣ) :
    (∏ i, quadWeight a b i) = ((∏ i, a i) * ∏ i, b i)^10 := by
  apply Units.ext
  simp [quadWeight,Fin.prod_univ_succ,quadricTorusIndex,quadricIndexPair]
  ring

theorem prod_pf (a b : Fin 5 → Eˣ) :
    (∏ i, pfWeight a b i) = ((∏ i, a i) * (∏ i, b i)^2)^10 := by
  apply Units.ext
  simp [pfWeight,Fin.prod_univ_succ,pfaffianTorusIndex,pfaffianIndexPair]
  ring

end Diagonal

end SelmerRank.HigherRecord
