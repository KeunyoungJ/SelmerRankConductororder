import SelmerRank.WeilPairAdmissible
import SelmerRank.QuadricWeilBetaChoice
import SelmerRank.QuadricChartLinear

/-! The actual level-four action on rational and finite adelic vectors.
Its integral admissible classes have the finite product cardinality,
including when a local orbit has no integral representative. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4900
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Filter MulAction Matrix
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.QuadricAdelicAction
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilLocal QuadricWeilBeta
open WeilPairAction WeilPairCoset WeilPairAdmissible

@[instance_reducible] def action (F : Type) [Field F] [CharZero F] :
    MulAction (GroupFour F) (Fin 20 → F) := (four F).action

attribute [local instance] action

section Scalar
variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]

theorem smul_project (g : Kernel F) (a : Fin 20 → F) :
    (project g)⁻¹ • a = quadricVectorTransform a g.val.1.val g.val.2.val :=
  (four F).act_project g a

theorem smul_map (f : F →+* E) (g : GroupFour F) (a : Fin 20 → F) :
    f ∘ (g • a) = (liftGroup f g) • (f ∘ a) := by
  obtain ⟨x,hx⟩ := project_surjective g⁻¹
  have hg : g = (project x)⁻¹ := by rw [hx,inv_inv]
  rw [hg,map_inv,smul_project,show liftGroup f (project x) = project (liftKernel f x) from rfl,
    smul_project,←quadricActionMatrix_field,←quadricActionMatrix_field]
  funext i
  rw [Function.comp_apply,f.map_mulVec,quadricActionMatrix_map]
  rfl

theorem smul_disc (g : GroupFour F) (a : Fin 20 → F) :
    quadricDiscriminant (g • a) = quadricDiscriminant a := by
  obtain ⟨x,hx⟩ := project_surjective g⁻¹
  have hg : g = (project x)⁻¹ := by rw [hx,inv_inv]
  have hd : x.val.1.val.det * x.val.2.val.det ^ 1 = 1 := (four F).character x
  rw [pow_one] at hd
  rw [hg,smul_project,quadricVectorTransform_relative_discriminant _ _ _ x.val.1.det_ne_zero,hd,one_pow,one_mul]

end Scalar

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

@[instance_reducible] def adelicAction (K : Type) [Field K] [NumberField K] :
    MulAction (GroupF K) (Models K 20) where
  smul g a v := g v • a v
  one_smul a := funext fun w => one_smul (GroupFour (LocalField w)) (a w)
  mul_smul g h a := funext fun w => mul_smul (g w) (h w) (a w)

attribute [local instance] adelicAction

def phi (K : Type) [Field K] [NumberField K] : GroupFour K →* GroupF K :=
  WeilBeta.finite (δGroup K)

theorem model_smul (g : GroupFour K) (a : Fin 20 → K) :
    model (g • a) = phi K g • model a :=
  funext fun w => smul_map (algebraMap K (LocalField w)) g a

theorem local_integral (g : GroupFour (LocalField v)) (hg : g ∈ groupU v)
    (a : Fin 20 → LocalField v) :
    localVectorIntegral v (g • a) ↔ localVectorIntegral v a := by
  obtain ⟨x,hx,he⟩ := (groupU v).inv_mem hg
  have h := (mem_pair v x.val).mp hx
  rw [show g = (project x)⁻¹ by rw [he,inv_inv],smul_project]
  exact quadricVectorTransform_localIntegral_iff v a _ _ h.1 h.2

theorem integral_smul (g : GroupF K) (hg : g ∈ quotientU K) (a : Models K 20) :
    integral (g • a) ↔ integral a :=
  forall_congr' fun w => local_integral w (g w) (hg w) (a w)

abbrev Local (x : Fin 20 → LocalField v) :=
  AdmissibleCoset (groupU v) x id (localVectorIntegral v)

abbrev Admissible (a : Fin 20 → K) := AdmissibleCoset (quotientU K) a model integral

abbrev Orbits (a : Fin 20 → K) := BetaIntegralOrbits (phi K) (quotientU K) a model integral beta

theorem local_card
    (a : Fin 20 → K) (ha : quadricDiscriminant a ≠ 0) :
    Finite (Local v (model a v)) ∧
    (localVectorIntegral v (model a v) → coeffOrder v (quadricDiscriminant a) = 0 →
      Nat.card (Local v (model a v)) = 1) := by
  apply local_counts v (groupU v) (model a v) _ ha quadricDiscriminant _
    (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ)) (quadricIntegralPolynomialValue v)
  · intro b hb
    let e := arrival v (four (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ b)
      (localVectorIntegral v)
    obtain ⟨_,_,h⟩ := allFour_bound (K:=K)
    let : Finite (arrivals v (four (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ b)
        (localVectorIntegral v)) := (h v b hb).1
    exact ⟨Finite.of_injective e e.injective,
      fun hν => (Nat.card_congr e).trans (allFour_one v b hb hν)⟩
  · intro g
    exact (smul_disc g (model a v)).trans
      (quadricDiscriminant_map a (algebraMap K (LocalField v))).symm

theorem admissible_card
    (a : Fin 20 → K) (ha : quadricDiscriminant a ≠ 0) :
    Finite (Admissible a) ∧
    Nat.card (Admissible a) = ∏ᶠ w : FinitePrime K, Nat.card (Local w (model a w)) ∧
    (Nonempty (Admissible a) ↔
      ∀ w : FinitePrime K, ∃ g : GroupFour (LocalField w), localVectorIntegral w (g • model a w)) :=
  global_counts groupU a _ (fun w => local_card w a ha)

theorem normalized_mass
    (a : Fin 20 → K) (ha : quadricDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFour (LocalField w), localVectorIntegral w (g • model a w))
    [Finite (stabilizer (GroupFour K) a)] :
    ∃ hfin : Finite (Orbits a),
      letI : Finite (Orbits a) := hfin
      letI : Fintype (Orbits a) := Fintype.ofFinite _
      (1:ℝ)/(∏ᶠ w : FinitePrime K, Nat.card (Local w (model a w))) *
        (∑ q : Orbits a, (1:ℝ)/Nat.card (stabilizer (betaSubgroup (phi K) (quotientU K)
          (beta q.1)) q.2.out.val)) = 1/Nat.card (stabilizer (GroupFour K) a) := by
  obtain ⟨hf,hc,hn⟩ := admissible_card a ha
  let : Nonempty (Admissible a) := hn.mpr hlocal
  rw [←hc]
  exact betaIntegralOrbit_normalized_mass (phi K) (quotientU K) a model integral
    integral_smul model_smul beta beta_cover beta_unique

end SelmerRank.QuadricAdelicAction
