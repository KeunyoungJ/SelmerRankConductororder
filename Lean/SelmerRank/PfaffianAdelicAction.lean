import SelmerRank.WeilPairAdmissible
import SelmerRank.PfaffianWeilBetaChoice
import SelmerRank.PfaffianChartLinear

/-! The actual level-five action on rational and finite adelic vectors.
Its integral admissible classes have the finite product cardinality,
including when a local orbit has no integral representative. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4900
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Filter MulAction Matrix
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.PfaffianAdelicAction
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilLocal PfaffianWeilBeta
open WeilPairAction WeilPairCoset WeilPairAdmissible

@[instance_reducible] def action (F : Type) [Field F] [CharZero F] :
    MulAction (GroupFive F) (Fin 50 → F) := (five F).action

attribute [local instance] action

section Scalar
variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]

theorem smul_project (g : Kernel F) (a : Fin 50 → F) :
    (project g)⁻¹ • a = pfaffianVectorTransform a g.val.2.val g.val.1.val :=
  (five F).act_project g a

theorem smul_map (f : F →+* E) (g : GroupFive F) (a : Fin 50 → F) :
    f ∘ (g • a) = (liftGroup f g) • (f ∘ a) := by
  obtain ⟨x,hx⟩ := project_surjective g⁻¹
  have hg : g = (project x)⁻¹ := by rw [hx,inv_inv]
  rw [hg,map_inv,smul_project,show liftGroup f (project x) = project (liftKernel f x) from rfl,
    smul_project,←pfaffianActionMatrix_field,←pfaffianActionMatrix_field]
  funext i
  rw [Function.comp_apply,f.map_mulVec,pfaffianActionMatrix_map]
  rfl

theorem smul_disc (hInv : FisherPfaffianRelativeInvariantInput) (g : GroupFive F) (a : Fin 50 → F) :
    pfaffianDiscriminant (g • a) = pfaffianDiscriminant a := by
  obtain ⟨x,hx⟩ := project_surjective g⁻¹
  have hg : g = (project x)⁻¹ := by rw [hx,inv_inv]
  have hd : x.val.2.val.det * x.val.1.val.det ^ 2 = 1 := (five F).character x
  rw [hg,smul_project,hInv F _ _ _ x.val.2.det_ne_zero x.val.1.det_ne_zero,hd,one_pow,one_mul]

end Scalar

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

@[instance_reducible] def adelicAction (K : Type) [Field K] [NumberField K] :
    MulAction (GroupF K) (Models K 50) where
  smul g a v := g v • a v
  one_smul a := funext fun w => one_smul (GroupFive (LocalField w)) (a w)
  mul_smul g h a := funext fun w => mul_smul (g w) (h w) (a w)

attribute [local instance] adelicAction

def phi (K : Type) [Field K] [NumberField K] : GroupFive K →* GroupF K :=
  WeilBeta.finite (δGroup K)

theorem model_smul (g : GroupFive K) (a : Fin 50 → K) :
    model (g • a) = phi K g • model a :=
  funext fun w => smul_map (algebraMap K (LocalField w)) g a

theorem local_integral (g : GroupFive (LocalField v)) (hg : g ∈ groupU v)
    (a : Fin 50 → LocalField v) :
    localVectorIntegral v (g • a) ↔ localVectorIntegral v a := by
  obtain ⟨x,hx,he⟩ := (groupU v).inv_mem hg
  have h := (mem_pair v x.val).mp hx
  rw [show g = (project x)⁻¹ by rw [he,inv_inv],smul_project]
  exact pfaffianVectorTransform_localIntegral_iff v a _ _ h.2 h.1

theorem integral_smul (g : GroupF K) (hg : g ∈ quotientU K) (a : Models K 50) :
    integral (g • a) ↔ integral a :=
  forall_congr' fun w => local_integral w (g w) (hg w) (a w)

abbrev Local (x : Fin 50 → LocalField v) :=
  AdmissibleCoset (groupU v) x id (localVectorIntegral v)

abbrev Admissible (a : Fin 50 → K) := AdmissibleCoset (quotientU K) a model integral

abbrev Orbits (a : Fin 50 → K) := BetaIntegralOrbits (phi K) (quotientU K) a model integral beta

theorem local_card (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0) :
    Finite (Local v (model a v)) ∧
    (localVectorIntegral v (model a v) → coeffOrder v (pfaffianDiscriminant a) = 0 →
      Nat.card (Local v (model a v)) = 1) := by
  apply local_counts v (groupU v) (model a v) _ ha pfaffianDiscriminant _
    (integralPolynomialValue v pfaffianDiscriminantPolynomial) (pfaffianIntegralPolynomialValue v)
  · intro b hb
    let e := arrival v (five (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ b)
      (localVectorIntegral v)
    obtain ⟨_,_,h⟩ := allFive_bound (K:=K) hInv
    let : Finite (arrivals v (five (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ b)
        (localVectorIntegral v)) := (h v b hb).1
    exact ⟨Finite.of_injective e e.injective,
      fun hν => (Nat.card_congr e).trans (allFive_one v hInv b hb hν)⟩
  · intro g
    exact (smul_disc hInv g (model a v)).trans
      (pfaffianDiscriminant_map a (algebraMap K (LocalField v))).symm

theorem admissible_card (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0) :
    Finite (Admissible a) ∧
    Nat.card (Admissible a) = ∏ᶠ w : FinitePrime K, Nat.card (Local w (model a w)) ∧
    (Nonempty (Admissible a) ↔
      ∀ w : FinitePrime K, ∃ g : GroupFive (LocalField w), localVectorIntegral w (g • model a w)) :=
  global_counts groupU a _ (fun w => local_card w hInv a ha)

theorem normalized_mass (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFive (LocalField w), localVectorIntegral w (g • model a w))
    [Finite (stabilizer (GroupFive K) a)] :
    ∃ hfin : Finite (Orbits a),
      letI : Finite (Orbits a) := hfin
      letI : Fintype (Orbits a) := Fintype.ofFinite _
      (1:ℝ)/(∏ᶠ w : FinitePrime K, Nat.card (Local w (model a w))) *
        (∑ q : Orbits a, (1:ℝ)/Nat.card (stabilizer (betaSubgroup (phi K) (quotientU K)
          (beta q.1)) q.2.out.val)) = 1/Nat.card (stabilizer (GroupFive K) a) := by
  obtain ⟨hf,hc,hn⟩ := admissible_card hInv a ha
  let : Nonempty (Admissible a) := hn.mpr hlocal
  rw [←hc]
  exact betaIntegralOrbit_normalized_mass (phi K) (quotientU K) a model integral
    integral_smul model_smul beta beta_cover beta_unique

end SelmerRank.PfaffianAdelicAction
