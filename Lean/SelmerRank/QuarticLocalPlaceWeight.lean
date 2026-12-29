import SelmerRank.QuarticActualAdelicMass
import SelmerRank.QuarticLowDiscCosets

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {F : Type} [Field F]

def quarticLocalSoluble (f : BinaryQuartic F) : Prop :=
  ∃ x y w : F,(x≠0∨y≠0) ∧ w^2=f.eval x y

theorem quarticLocalSoluble_transform (f : BinaryQuartic F) (g : GL (Fin 2) F)
    (hs : quarticLocalSoluble (f.transform g.val)) : quarticLocalSoluble f := by
  obtain ⟨x,y,w,hxy,hw⟩ := hs
  let X := g.val 0 0*x+g.val 0 1*y
  let Y := g.val 1 0*x+g.val 1 1*y
  have hn : X≠0∨Y≠0 := by
    by_contra! h
    let z : Fin 2→F := ![x,y]
    have hz : g.val *ᵥ z=0 := by
      funext i
      fin_cases i
      · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,z,X] using h.1
      · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,z,Y] using h.2
    have he : g.inv *ᵥ (g.val *ᵥ z)=z := by rw [mulVec_mulVec,g.inv_val,one_mulVec]
    rw [hz,mulVec_zero] at he
    exact hxy.elim (fun hx=>hx (congrFun he.symm 0)) (fun hy=>hy (congrFun he.symm 1))
  refine ⟨X,Y,g.val.det*w,hn,?_⟩
  rw [mul_pow,hw,BinaryQuartic.transform_eval]
  change g.val.det^2*(g.val.det⁻¹^2*f.eval X Y)=f.eval X Y
  rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ g.det_ne_zero,one_pow,one_mul]

theorem quarticLocalSoluble_transform_iff [CharZero F] (f : BinaryQuartic F) (g : GL (Fin 2) F) :
    quarticLocalSoluble (f.transform g.val) ↔ quarticLocalSoluble f := by
  constructor
  · exact quarticLocalSoluble_transform f g
  · intro hs
    apply quarticLocalSoluble_transform (f.transform g.val) g⁻¹
    rw [BinaryQuartic.transform_mul]
    change quarticLocalSoluble (f.transform (g.val*g.inv))
    rw [g.val_inv,BinaryQuartic.transform_one]
    exact hs

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

local instance placeWeightCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem quarticLocalSoluble_projective_iff (f : BinaryQuartic (LocalField v)) (g : LocalQuarticPGL v) :
    quarticLocalSoluble (g • f) ↔ quarticLocalSoluble f := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have he : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←he,quarticProjective_smul_mk]
  exact quarticLocalSoluble_transform_iff f a

def quarticPlaceOrder (x : LocalField v) : ℤ :=
  if x=0 then 0 else -(localValuation v x).log

theorem quarticPlaceOrder_algebraMap (x : K) :
    quarticPlaceOrder v (algebraMap K (LocalField v) x)=coeffOrder v x := by
  by_cases hx : x=0
  · simp [hx,quarticPlaceOrder,coeffOrder]
  · unfold quarticPlaceOrder
    rw [ite_eq_right ((map_ne_zero _).mpr hx),localValuation_algebraMap_exp v hx,WithZero.log_exp,neg_neg]

def quarticPlaceContent (f : BinaryQuartic (LocalField v)) : ℤ :=
  (if f.normalizedA=0 then 2*quarticPlaceOrder v f.normalizedB
   else if f.normalizedB=0 then 3*quarticPlaceOrder v f.normalizedA
   else min (3*quarticPlaceOrder v f.normalizedA) (2*quarticPlaceOrder v f.normalizedB))/12

def quarticPlaceWeight (c : ℤ) (f : BinaryQuartic (LocalField v)) : ℝ :=
  if f.IsLocalIntegral v ∧ localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧
    quarticPlaceContent v f=c ∧ quarticLocalSoluble f
  then 1/Nat.card (LocalQuarticAdmissible v f) else 0

namespace QuarticDescent

theorem local_arrival_invariants (p : Pair K) (f : Fiber p) (g : LocalQuarticPGL v) :
    (g • quarticAdelicModel f.val v).normalizedA=algebraMap K (LocalField v) p.val.1 ∧
    (g • quarticAdelicModel f.val v).normalizedB=algebraMap K (LocalField v) p.val.2 := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have hg : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←hg,quarticProjective_smul_mk]
  have h := (quarticAdelicModel f.val v).normalized_transform a.val a.det_ne_zero
  rw [h.1,h.2.1]
  change (f.val.map (algebraMap K (LocalField v))).normalizedA=algebraMap K (LocalField v) p.val.1 ∧
    (f.val.map (algebraMap K (LocalField v))).normalizedB=algebraMap K (LocalField v) p.val.2
  constructor
  · rw [←f.property.1]
    simp [BinaryQuartic.normalizedA,f.val.map_I,map_div₀,map_neg,map_ofNat]
  · rw [←f.property.2.1]
    simp [BinaryQuartic.normalizedB,f.val.map_J,map_div₀,map_neg,map_ofNat]

theorem local_arrival_content (p : Pair K) (f : Fiber p) (g : LocalQuarticPGL v) :
    quarticPlaceContent v (g • quarticAdelicModel f.val v)=contentOrder v p := by
  obtain ⟨hA,hB⟩ := local_arrival_invariants v p f g
  unfold quarticPlaceContent contentOrder weightedOrder
  rw [hA,hB,quarticPlaceOrder_algebraMap,quarticPlaceOrder_algebraMap]
  by_cases ha : p.val.1=0 <;> by_cases hb : p.val.2=0 <;> simp [ha,hb]

theorem local_arrivalWeight (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : 0≤contentOrder v p) (g : LocalQuarticPGL v)
    (hg : (g • quarticAdelicModel f.val v).IsLocalIntegral v) :
    quarticPlaceWeight v (contentOrder v p) (g • quarticAdelicModel f.val v)=
      1/Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f.val v)) := by
  obtain ⟨hA,hB⟩ := local_arrival_invariants v p f g
  obtain ⟨ha,hb⟩ := nonnegative_content_orders p v hp
  have h₁ : localValuation v (g • quarticAdelicModel f.val v).normalizedA≤1 := by
    rw [hA]
    exact localValuation_algebraMap_le_one v _ ha
  have h₂ : localValuation v (g • quarticAdelicModel f.val v).normalizedB≤1 := by
    rw [hB]
    exact localValuation_algebraMap_le_one v _ hb
  have hsol : quarticLocalSoluble (g • quarticAdelicModel f.val v) :=
    (quarticLocalSoluble_projective_iff v _ g).mpr (hs.1 v)
  rw [quarticPlaceWeight,ite_eq_left ⟨hg,h₁,h₂,local_arrival_content v p f g,hsol⟩]
  rw [Nat.card_congr (AdmissibleCoset.translateEquiv (localQuarticU v) g (quarticAdelicModel f.val v)
    (fun x=>x.IsLocalIntegral v))]

end QuarticDescent

theorem quarticPlaceWeight_low_disc (c : ℤ) (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant≤1)
    (hA : localValuation v f.normalizedA≤1) (hB : localValuation v f.normalizedB≤1)
    (hc : quarticPlaceContent v f=c) (hs : quarticLocalSoluble f) :
    quarticPlaceWeight v c f=1 := by
  rw [quarticPlaceWeight,ite_eq_left ⟨hf,hA,hB,hc,hs⟩,localQuarticAdmissible_low_disc_card v f hf hd hν]
  norm_num

end SelmerRank
