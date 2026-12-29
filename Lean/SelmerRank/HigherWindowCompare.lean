import SelmerRank.HigherWindowTail

/-! A finite translate is removed before applying the cusp bound.
A fixed nonzero clearing scalar preserves the zero pattern. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]

omit [NumberField K] in
theorem good_smul (D : CuspData) (a : K) (ha : a ≠ 0) (x : Fin d → K) (hx : Good D x) :
    Good D (a • x) := by
  intro U h
  exact hx U fun i hi => (mul_eq_zero.mp (h i hi)).resolve_left ha

def scaleArch (a : K) (f : Vectors K d) : Vectors K d :=
  fun v i => algebraMap K v.Completion a * f v i

omit [NumberField K] [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] in
theorem scale_action (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (g : Arch G) (a : K) (f : Vectors K d) :
    action L g (scaleArch a f) = scaleArch a (action L g f) := by
  funext v
  exact Matrix.mulVec_smul (L v (g v)) (algebraMap K v.Completion a) (f v)

omit [NumberField K] in
theorem scale_embed (a : K) (x : Fin d → K) :
    embed (a • x) = scaleArch a (embed x) := by
  funext v i
  exact map_mul _ _ _

def Translate (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (W : Set (Arch G)) (H t : ℝ) (g : Arch G) (x : Fin d → K) :=
  ∃ w ∈ W, ∃ f : Vectors K d, (∀ v i, ‖f v i‖ ≤ H * height K t) ∧
    embed x = action L g (action L w f)

def tally (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (P : (Fin d → K) → Prop) (W : Set (Arch G)) (H t : ℝ) (g : Arch G) : ℝ≥0∞ :=
  ∑' x : Fin d → K, if P x ∧ Translate L W H t g x then 1 else 0

theorem scale_bound (a : K) (H : ℝ) (hH : 0 < H) :
    ∃ H' : ℝ, 0 < H' ∧ ∀ (t : ℝ) (f : Vectors K d),
      (∀ v i, ‖f v i‖ ≤ H * height K t) → ∀ v i, ‖scaleArch a f v i‖ ≤ H' * height K t := by
  let C := 1 + ∑ v : InfinitePlace K, ‖algebraMap K v.Completion a‖
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C*H,mul_pos hC hH,fun t f hf v i => ?_⟩
  rw [scaleArch,norm_mul,mul_assoc]
  apply mul_le_mul _ (hf v i) (norm_nonneg _) hC.le
  exact (Finset.single_le_sum (f:=fun v : InfinitePlace K => ‖algebraMap K v.Completion a‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)

omit [∀ v, TopologicalSpace (G v)] in
theorem tally_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h) (D : CuspData)
    (P : (Fin d → K) → Prop) (W : Set (Arch G)) (H : ℝ) (hH : 0 < H)
    (δ : Arch G) (R : (Fin d → K) → Fin d → K) (hinj : Function.Injective R)
    (hR : ∀ x, embed (R x) = action L δ⁻¹ (embed x))
    (a : K) (ha : a ≠ 0) (hP : ∀ x, P x → Good D (R x) ∧
      ∀ i, a*R x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)) :
    ∃ H' : ℝ, 0 < H' ∧ ∀ t g, tally L P W H t (δ*g) ≤ count L D W H' t g := by
  obtain ⟨H',hh,hb⟩ := scale_bound (d:=d) a H hH
  let F := fun x => a • R x
  have hf : Function.Injective F := by
    intro x y h
    apply hinj
    funext i
    exact mul_left_cancel₀ ha (congrFun h i)
  refine ⟨H',hh,fun t g => ENNReal.summable.tsum_le_tsum_of_inj F hf
    (fun _ _ => zero_le) (fun x => ?_) ENNReal.summable⟩
  split
  next h =>
    obtain ⟨hp,w,hw,f,hf',hx⟩ := h
    obtain ⟨hg,hi⟩ := hP x hp
    have hwin : Window L D W H' t g (F x) := by
      refine ⟨good_smul D a ha _ hg,hi,w,hw,scaleArch a f,hb t f hf',?_⟩
      change embed (a • R x) = _
      rw [scale_embed,hR,hx,←action_mul L hm,inv_mul_cancel_left,
        scale_action,scale_action]
    rw [ite_eq_left hwin]
  next => exact zero_le

end SelmerRank.HigherSiegel
