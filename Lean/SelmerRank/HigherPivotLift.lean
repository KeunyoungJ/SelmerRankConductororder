import SelmerRank.HigherPivotGraph

/-! The pivot test represents precisely equality of two valid
lifts in the product of central quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open HigherWeilLattice WeilPairAction QuarticPoint
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m n d k : ℕ}
    {N G : InfinitePlace K → Type} [∀ v, Group (N v)] [∀ v, Group (G v)]
    (C : ∀ v, Chart v.Completion (N v) (G v) m n k d)
    (i : Fin n)

theorem lift_det (a : LiftPair K m n) (h : PivotValid k i a) (v : InfinitePlace K) :
    (a.1.map (archEval v)).det * (a.2.map (archEval v)).det ^ k = 1 := by
  change ((archEval v).mapMatrix a.1).det * ((archEval v).mapMatrix a.2).det ^ k = 1
  rw [←RingHom.map_det,←RingHom.map_det,←map_pow,←map_mul,h.1,map_one]

def windowLift (a : LiftPair K m n) (h : PivotValid k i a) (v : InfinitePlace K) : N v :=
  ((C v).lift _ _ (lift_det i a h v)).choose

theorem lift_spec (a : LiftPair K m n) (h : PivotValid k i a) (v : InfinitePlace K) :
    (C v).span (windowLift C i a h v) = a.1.map (archEval v) ∧
      (C v).quad (windowLift C i a h v) = a.2.map (archEval v) :=
  ((C v).lift _ _ (lift_det i a h v)).choose_spec

theorem lift_nonzero (a : LiftPair K m n) (h : PivotValid k i a) (v : InfinitePlace K) :
    (C v).quad (windowLift C i a h v) i i ≠ 0 := by
  rw [(lift_spec C i a h v).2,Matrix.map_apply]
  exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.2.2.2 v))

def liftProject (a : LiftPair K m n) : Arch G :=
  if h : PivotValid k i a then fun v => ((C v).project (windowLift C i a h v))⁻¹ else 1

theorem lift_project_eq (a b : LiftPair K m n) (ha : PivotValid k i a) (hb : PivotValid k i b) :
    liftProject C i a = liftProject C i b ↔ samePivot i a b := by
  rw [liftProject,dite_eq_left ha,liftProject,dite_eq_left hb,funext_iff]
  have he (v : InfinitePlace K) :
      ((C v).project (windowLift C i a ha v))⁻¹ = ((C v).project (windowLift C i b hb v))⁻¹ ↔
      PivotEq i (a.1.map (archEval v)) (b.1.map (archEval v))
        (a.2.map (archEval v)) (b.2.map (archEval v)) := by
    rw [_root_.inv_inj,pivot_eq _ _ _ _ (lift_nonzero C i a ha v) (lift_nonzero C i b hb v),
      (lift_spec C i a ha v).1,(lift_spec C i a ha v).2,(lift_spec C i b hb v).1,(lift_spec C i b hb v).2]
  simp_rw [he]
  have hm (v : InfinitePlace K) (z : mixedSpace K) {s : ℕ} (A : Mat s (mixedSpace K)) :
      (z • A).map (archEval v) = archEval v z • A.map (archEval v) := by
    apply Matrix.ext
    intro j l
    exact map_mul (archEval v) z (A j l)
  have eq {s : ℕ} (A B : Mat s (mixedSpace K)) :
      (∀ v : InfinitePlace K, A.map (archEval v) = B.map (archEval v)) ↔ A = B := by
    refine ⟨fun h => ?_,fun h v => by rw [h]⟩
    apply Matrix.ext
    intro j l
    exact archCompletionOfMixed_ext (fun v => by rw [←archEval_apply,←archEval_apply]; exact congrFun (congrFun (h v) j) l)
  simp only [samePivot,PivotEq,Matrix.map_apply,←map_pow,←hm,forall_and,eq]


def kernelPair (h : ∀ v, N v) : LiftPair K m n :=
  (mixedMatrix (fun v => (C v).span (h v)), mixedMatrix (fun v => (C v).quad (h v)))

theorem kernel_pair (h : ∀ v, N v) (v : InfinitePlace K) :
    (kernelPair C h).1.map (archEval v) = (C v).span (h v) ∧
      (kernelPair C h).2.map (archEval v) = (C v).quad (h v) := by
  constructor
  · apply Matrix.ext
    intro j l
    exact congrFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _) v
  · apply Matrix.ext
    intro j l
    exact congrFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _) v

theorem kernel_valid (h : ∀ v, N v)
    (ha : ∀ v j l, ‖(C v).span (h v) j l‖ ≤ 2)
    (hb : ∀ v j l, ‖(C v).quad (h v) j l‖ ≤ 2)
    (hp : ∀ v, 1/2 ≤ ‖(C v).quad (h v) i i‖) :
    PivotValid k i (kernelPair C h) := by
  refine ⟨?_,fun v j l => ?_,fun v j l => ?_,fun v => ?_⟩
  · apply archCompletionOfMixed_ext
    intro v
    rw [←archEval_apply,←archEval_apply,map_mul,map_pow,map_one,RingHom.map_det,RingHom.map_det]
    change ((kernelPair C h).1.map (archEval v)).det * ((kernelPair C h).2.map (archEval v)).det ^ k = _
    rw [(kernel_pair C h v).1,(kernel_pair C h v).2,(C v).character]
  · change ‖((kernelPair C h).1.map (archEval v)) j l‖ ≤ 2
    rw [(kernel_pair C h v).1]
    exact ha v j l
  · change ‖((kernelPair C h).2.map (archEval v)) j l‖ ≤ 2
    rw [(kernel_pair C h v).2]
    exact hb v j l
  · change 1/2 ≤ ‖((kernelPair C h).2.map (archEval v)) i i‖
    rw [(kernel_pair C h v).2]
    exact hp v

theorem lift_kernel (h : ∀ v, N v) (ha : PivotValid k i (kernelPair C h)) :
    windowLift C i (kernelPair C h) ha = h :=
  funext fun v => (C v).ext _ _ ((lift_spec C i _ ha v).1.trans (kernel_pair C h v).1)
    ((lift_spec C i _ ha v).2.trans (kernel_pair C h v).2)


def pivotWindow : Set (Arch G) := liftProject C i '' {a | PivotValid k i a}

theorem window_mem (g : Arch G) :
    g ∈ pivotWindow C i ↔ ∀ v, ∃ u : N v, ((C v).project u)⁻¹ = g v ∧
      (∀ j l, ‖(C v).span u j l‖ ≤ 2) ∧ (∀ j l, ‖(C v).quad u j l‖ ≤ 2) ∧
      1/2 ≤ ‖(C v).quad u i i‖ := by
  constructor
  · rintro ⟨a,ha,rfl⟩ v
    change PivotValid k i a at ha
    rw [liftProject,dite_eq_left ha]
    refine ⟨windowLift C i a ha v,rfl,?_,?_,?_⟩
    · rw [(lift_spec C i a ha v).1]
      exact ha.2.1 v
    · rw [(lift_spec C i a ha v).2]
      exact ha.2.2.1 v
    · rw [(lift_spec C i a ha v).2]
      exact ha.2.2.2 v
  · intro h
    choose u he ha hb hc using h
    have h₁ := kernel_valid C i u ha hb hc
    refine ⟨kernelPair C u,h₁,?_⟩
    rw [liftProject,dite_eq_left h₁,lift_kernel C i u h₁]
    exact funext he


variable (L : ∀ R : Type, [CommRing R] → Mat m R → Mat n R → Mat d R)
    (hL : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) a b,
      (L R a b).map φ = L S (a.map φ) (b.map φ))
    (hact : ∀ v a b x, L v.Completion a b *ᵥ x = (C v).transform x a b)

include hL hact in
theorem lift_action (z : WindowArgs K d) (a : LiftPair K m n) (ha : PivotValid k i a) :
    (coords d K).symm z.1 = L _ a.1 a.2 *ᵥ z.2 ↔
      z.1 = vectorCoords (fun v => (C v).act (liftProject C i a v) (tupleEquiv d K z.2 v)) := by
  let w := fun v => (C v).act (liftProject C i a v) (tupleEquiv d K z.2 v)
  have he : tupleEquiv d K (L _ a.1 a.2 *ᵥ z.2) = w := by
    funext v j
    change archCompletionOfMixed v ((L _ a.1 a.2 *ᵥ z.2) j) = (C v).act (liftProject C i a v) _ j
    rw [←archEval_apply,(archEval v).map_mulVec,hL,hact,liftProject,dite_eq_left ha,
      (C v).act_project,(lift_spec C i a ha v).1,(lift_spec C i a ha v).2]
    exact congrArg (fun x => (C v).transform x (a.1.map (archEval v)) (a.2.map (archEval v)) j)
      (funext fun l => archEval_apply v (z.2 l))
  rw [← (coords d K).injective.eq_iff,ContinuousLinearEquiv.apply_symm_apply]
  change z.1 = _ ↔ _ = coords d K ((tupleEquiv d K).symm w)
  rw [←he,Equiv.symm_apply_apply]

include hL hact in
theorem lift_image (z : WindowArgs K d) :
    liftProject C i '' {a | (z,a) ∈ liftRegion L k i} =
      {g ∈ pivotWindow C i | z.1 = vectorCoords (fun v => (C v).act (g v) (tupleEquiv d K z.2 v))} := by
  ext g
  constructor
  · rintro ⟨a,⟨ha,he⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,(lift_action C i L hL hact z a ha).mp he⟩
  · rintro ⟨⟨a,ha,rfl⟩,he⟩
    exact ⟨a,⟨ha,(lift_action C i L hL hact z a ha).mpr he⟩,rfl⟩

include hL hact in
theorem pivot_layer (j : ℕ) :
    UniformRegion (fun _ : Unit => {z : WindowArgs K d | (j:ℕ∞) ≤
      {g ∈ pivotWindow C i | z.1 = vectorCoords (fun v => (C v).act (g v) (tupleEquiv d K z.2 v))}.encard}) := by
  let : FiniteDimensional ℝ (Mat m (mixedSpace K)) := Module.Finite.matrix
  let : FiniteDimensional ℝ (Mat n (mixedSpace K)) := Module.Finite.matrix
  have h := UniformRegion.layer_image (lift_region (K:=K) L hL k i) (distinct_region i)
    (fun _ => liftProject C i) (fun _ _ a b ha hb => not_congr (lift_project_eq C i a b ha.1 hb.1).symm) j
  convert h using 1
  funext t
  ext z
  rw [mem_ofPred_eq,mem_ofPred_eq,lift_image C i L hL hact z]


local instance liftChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem pivot_layer_four (j : ℕ) :
    UniformRegion (fun _ : Unit => {z : WindowArgs K 20 | (j:ℕ∞) ≤
      {g ∈ pivotWindow (fun v => four v.Completion) 0 |
        z.1 = vectorCoords (fun v => (four v.Completion).act (g v) (tupleEquiv 20 K z.2 v))}.encard}) :=
  pivot_layer _ 0 (fun _ _ => quadricActionMatrix) (fun _ _ _ _ φ => quadricActionMatrix_map φ)
    (fun _ a b x => quadricActionMatrix_field x a b) j

theorem pivot_layer_five (j : ℕ) :
    UniformRegion (fun _ : Unit => {z : WindowArgs K 50 | (j:ℕ∞) ≤
      {g ∈ pivotWindow (fun v => five v.Completion) 0 |
        z.1 = vectorCoords (fun v => (five v.Completion).act (g v) (tupleEquiv 50 K z.2 v))}.encard}) :=
  pivot_layer _ 0 (fun _ _ => pfaffianActionMatrix) (fun _ _ _ _ φ => pfaffianActionMatrix_map φ)
    (fun _ a b x => pfaffianActionMatrix_field x a b) j

end SelmerRank.HigherSiegel
