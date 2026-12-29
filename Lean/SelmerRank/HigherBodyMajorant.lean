import SelmerRank.HigherWeightedBody
import SelmerRank.HigherRawShell
import SelmerRank.HigherWeilNormalized

/-! The lattice majorant has the finite local multiplicity and the
archimedean window weight of the same model. Its support allows the
exact-order and torsion conditions to be dropped in the upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {J : Pair K → Type} [∀ a, Fintype (J a)]
    {G : Type} [Group G] [MulAction G (Vectors K d)]

def latticeWeight (p : (Fin d → K) → Fin 2 → K) (s : ∀ a, J a → Vectors K d)
    (T : Finset (Pair K)) (w : (Fin d → K) → ℝ) (W : Set G)
    (y : Fin d → K) (g : G) : ℝ≥0∞ :=
  if h : regular (p y) then
    let a : Pair K := ⟨(p y 0,p y 1),h⟩
    if a ∈ T then ENNReal.ofReal (w y) * ∑ j, weightOf (s a j) (embed y) g W else 0
  else 0

omit [NumberField K] in
theorem latticeWeight_eq (p : (Fin d → K) → Fin 2 → K) (s : ∀ a, J a → Vectors K d)
    (T : Finset (Pair K)) (w : (Fin d → K) → ℝ) (W : Set G)
    (a : Pair K) (ha : a ∈ T) (y : Fin d → K)
    (hp : p y 0 = a.val.1 ∧ p y 1 = a.val.2) (g : G) :
    latticeWeight p s T w W y g = ENNReal.ofReal (w y) * ∑ j, weightOf (s a j) (embed y) g W := by
  have hr : regular (p y) := by rw [regular,hp.1,hp.2]; exact a.property
  have he : (⟨(p y 0,p y 1),hr⟩ : Pair K) = a := Subtype.ext (Prod.ext hp.1 hp.2)
  rw [latticeWeight,dite_eq_left hr,he,ite_eq_left ha]

def tested (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) :=
  (pairs hC c X Z).filter fun p => U X (pairClass p) = 1

theorem tested_mem (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) (i : ExactIndex hC m U c X Z) :
    i.1.val ∈ tested hC U c X Z := by
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp i.1.property
  exact Finset.mem_filter.mpr ⟨h,h'.2⟩

section General
variable {A : InfinitePlace K → Type} [∀ v, Group (A v)] [MulAction (Arch A) (Vectors K d)]
    [MeasurableSpace (Arch A)] [MeasurableMul₂ (Arch A)] [MeasurableInv (Arch A)]
    {R Q I : Type} [Group R] [MulAction R (Fin d → K)] [Fintype Q] [Fintype I]

def latticeBody (μ : Measure (Arch A)) (F S : Q → Set (Arch A))
    (P : Q → (Fin d → K) → Prop) (p : (Fin d → K) → Fin 2 → K)
    (s : ∀ a, J a → Vectors K d) (T : Finset (Pair K))
    (w : (Fin d → K) → ℝ) (W : Set (Arch A)) :=
  ∑ q, ∫⁻ g in F q ∩ S q, ∑' y : Fin d → K,
    if P q y then latticeWeight p s T w W y g else 0 ∂μ

theorem lattice_body (L : ∀ v, A v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f) (μ : Measure (Arch A)) (F S : Q → Set (Arch A))
    (hS : ∀ q, NullMeasurableSet (F q ∩ S q) μ)
    (W : Set (Arch A)) (hW : MeasurableSet W) (H t : ℝ)
    (P : Q → (Fin d → K) → Prop) (B : Q → Finset (Fin d → K))
    (hs : ∀ q, ∀ g ∈ S q, ∀ y, P q y → Translate L W H t g y → y ∈ B q)
    (x : I → Fin d → K) (p : (Fin d → K) → Fin 2 → K)
    (s : ∀ a, J a → Vectors K d) (T : Finset (Pair K)) (a : I → Pair K) (j : ∀ i, J (a i))
    (ha : ∀ i, a i ∈ T) (hp : ∀ i, p (x i) 0 = (a i).val.1 ∧ p (x i) 1 = (a i).val.2)
    (hinv : ∀ (g : R) y, p (g • y) = p y)
    (w : (Fin d → K) → ℝ) (hw : ∀ (g : R) y, w (g • y) = w y)
    (sol : (Fin d → K) → Prop) (hsol : ∀ i (g : R), sol (g • x i))
    (hr : ∀ i v k, ‖s (a i) (j i) v k‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    [∀ i, Finite (stabilizer (Arch A) (s (a i) (j i)))] :
    bodyMass μ F S (fun i => ENNReal.ofReal (w (x i)))
      (fun i q g => ∑' y : IntegralOrbitPoint (G:=R) (x i) (P q),
        weightOf (s (a i) (j i)) (embed y.val) g W) ≤
      latticeBody μ F S (fun q y => P q y ∧ sol y) p s T w W := by
  let Φ := fun q y g => if P q y ∧ sol y then latticeWeight p s T w W y g else 0
  refine (weighted_body L hact μ F S hS W hW H t P B hs x (fun i => s (a i) (j i))
    (fun i => ENNReal.ofReal (w (x i))) hr hdis Φ ?_).trans ?_
  · intro i q y hy hP g
    obtain ⟨b,rfl⟩ := hy
    rw [show Φ q (b • x i) g = _ from ite_eq_left (And.intro hP (hsol i b)),
      latticeWeight_eq _ _ _ _ _ (a i) (ha i) _ (by rw [hinv]; exact hp i),hw]
    exact mul_le_mul_right (Finset.single_le_sum
      (f:=fun k => weightOf (s (a i) k) (embed (b • x i)) g W)
      (fun _ _ => zero_le) (Finset.mem_univ (j i))) _
  · refine Finset.sum_le_sum fun q _ => lintegral_mono fun g => ?_
    refine (ENNReal.sum_le_tsum (s:=B q) (f:=fun y => Φ q y g)).trans_eq ?_
    apply tsum_congr
    intro y
    by_cases h : P q y ∧ sol y <;> simp [Φ,h]

end General

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

theorem localWeightFour_smul (g : GroupFour K) (x : Fin 20 → K) :
    localWeight (g • x) = localWeight x := by
  rw [localWeight,localWeight,model_smul]
  apply finprod_congr
  intro v
  exact congrArg (fun n : ℕ => (1:ℝ)/n) (Nat.card_congr
    (AdmissibleCoset.translateEquiv (QuadricWeilLocal.groupU v) (phi K g v)
      (WeilPairAdmissible.model x v) (localVectorIntegral v)))

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

theorem localWeightFive_smul (g : GroupFive K) (x : Fin 50 → K) :
    localWeight (g • x) = localWeight x := by
  rw [localWeight,localWeight,model_smul]
  apply finprod_congr
  intro v
  exact congrArg (fun n : ℕ => (1:ℝ)/n) (Nat.card_congr
    (AdmissibleCoset.translateEquiv (PfaffianWeilLocal.groupU v) (phi K g v)
      (WeilPairAdmissible.model x v) (localVectorIntegral v)))

end Five

end SelmerRank.HigherSiegel
