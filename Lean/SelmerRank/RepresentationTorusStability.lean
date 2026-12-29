import SelmerRank.TraceFreeTorusWeights
import SelmerRank.TorusLocalDenominator

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem torusStability_of_finite_cocharacter_kernel (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hfin : ∀ x : ι→ℚ,MvPolynomial.eval x (P.map (Int.castRingHom ℚ))≠0 →
      {l : κ→ℤ | ∀ i,x i≠0→torusWeightValue w l i=0}.Finite) :
    TorusDiscriminantStability P w := by
  intro x hx l hl
  by_contra hn
  have hi : ∃ j,l j≠0 := by by_contra! h; exact hn (funext h)
  obtain ⟨j,hj⟩ := hi
  let S := {l : κ→ℤ | ∀ i,x i≠0→torusWeightValue w l i=0}
  let : Finite S := (hfin x hx).to_subtype
  let f (n : ℕ) : S := ⟨fun k=>(n:ℤ)*l k,by
    intro i hi
    unfold torusWeightValue
    calc
      _ = (n:ℤ)*∑ k,w i k*l k := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 0 := by rw [show ∑ k,w i k*l k=0 from hl i hi,mul_zero]⟩
  have hf : Function.Injective f := by
    intro a b he
    have h := congrFun (congrArg Subtype.val he) j
    change (a:ℤ)*l j=(b:ℤ)*l j at h
    exact_mod_cast (mul_right_cancel₀ hj h)
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

def quadricDiagonalCoordinates {F : Type} [Field F] (p : (Fin 2→F)×(Fin 4→F)) (a : Fin 20→F) : Fin 20→F :=
  fun i=>let k := quadricTorusIndex i; p.1 k.1*p.2 k.2.1*p.2 k.2.2*a i

def pfaffianDiagonalCoordinates {F : Type} [Field F] (p : (Fin 5→F)×(Fin 5→F)) (a : Fin 50→F) : Fin 50→F :=
  fun i=>let k := pfaffianTorusIndex i; p.1 k.1*p.2 k.2.1*p.2 k.2.2*a i

def quadricRationalTorusPair (l : Fin 1⊕Fin 3→ℤ) : (Fin 2→ℚ)×(Fin 4→ℚ) :=
  (fun i=>(2:ℚ)^(quadricTorusFirst l i),fun i=>(2:ℚ)^(quadricTorusSecond l i))

def pfaffianRationalTorusPair (l : Fin 4⊕Fin 4→ℤ) : (Fin 5→ℚ)×(Fin 5→ℚ) :=
  (fun i=>(2:ℚ)^(pfaffianTorusFirst l i),fun i=>(2:ℚ)^(pfaffianTorusSecond l i))

theorem traceFreeRationalExponent_injective (scale n : ℕ) (hs : 0<scale) :
    Function.Injective (fun l : Fin n→ℤ=>fun i=>(2:ℚ)^(traceFreeExponent scale n l i)) := by
  intro a b h
  apply traceFreeExponent_injective scale n hs
  funext i
  exact zpow_right_injective₀ (by norm_num : (0:ℚ)<2) (by norm_num) (congrFun h i)

theorem quadricRationalTorusPair_injective : Function.Injective quadricRationalTorusPair := by
  intro a b h
  have h1 := traceFreeRationalExponent_injective 4 1 (by decide) (congrArg Prod.fst h)
  have h2 := traceFreeRationalExponent_injective 4 3 (by decide) (congrArg Prod.snd h)
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr i=>exact congrFun h2 i

theorem pfaffianRationalTorusPair_injective : Function.Injective pfaffianRationalTorusPair := by
  intro a b h
  have h1 := traceFreeRationalExponent_injective 5 4 (by decide) (congrArg Prod.fst h)
  have h2 := traceFreeRationalExponent_injective 5 4 (by decide) (congrArg Prod.snd h)
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr i=>exact congrFun h2 i

theorem quadricRationalTorusPair_det (l : Fin 1⊕Fin 3→ℤ) :
    (∏ i,(quadricRationalTorusPair l).1 i)=1 ∧ (∏ i,(quadricRationalTorusPair l).2 i)=1 := by
  constructor
  · change (∏ i,(2:ℚ)^(traceFreeExponent 4 1 (l∘Sum.inl) i))=1
    rw [rat_two_zpow_product,traceFreeExponent_sum 4 1 (by decide),zpow_zero]
  · change (∏ i,(2:ℚ)^(traceFreeExponent 4 3 (l∘Sum.inr) i))=1
    rw [rat_two_zpow_product,traceFreeExponent_sum 4 3 (by decide),zpow_zero]

theorem pfaffianRationalTorusPair_det (l : Fin 4⊕Fin 4→ℤ) :
    (∏ i,(pfaffianRationalTorusPair l).1 i)=1 ∧ (∏ i,(pfaffianRationalTorusPair l).2 i)=1 := by
  constructor
  · change (∏ i,(2:ℚ)^(traceFreeExponent 5 4 (l∘Sum.inl) i))=1
    rw [rat_two_zpow_product,traceFreeExponent_sum 5 4 (by decide),zpow_zero]
  · change (∏ i,(2:ℚ)^(traceFreeExponent 5 4 (l∘Sum.inr) i))=1
    rw [rat_two_zpow_product,traceFreeExponent_sum 5 4 (by decide),zpow_zero]

theorem quadricRationalTorusPair_action (l : Fin 1⊕Fin 3→ℤ) (a : Fin 20→ℚ) (i : Fin 20) :
    quadricDiagonalCoordinates (quadricRationalTorusPair l) a i=(2:ℚ)^(torusWeightValue quadricIntegerWeight l i)*a i := by
  rw [quadricIntegerWeight_value]
  unfold quadricDiagonalCoordinates quadricRationalTorusPair
  rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_add₀ (by norm_num : (2:ℚ)≠0)]

theorem pfaffianRationalTorusPair_action (l : Fin 4⊕Fin 4→ℤ) (a : Fin 50→ℚ) (i : Fin 50) :
    pfaffianDiagonalCoordinates (pfaffianRationalTorusPair l) a i=(2:ℚ)^(torusWeightValue pfaffianIntegerWeight l i)*a i := by
  rw [pfaffianIntegerWeight_value]
  unfold pfaffianDiagonalCoordinates pfaffianRationalTorusPair
  rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_add₀ (by norm_num : (2:ℚ)≠0)]

/-- The restriction of the published finite stabilizer theorem to the
determinant-one diagonal matrices. The central torus has finite
intersection with this product of special-linear groups. -/
def QuadricFiniteDiagonalStabilizerInput : Prop :=
  ∀ a : Fin 20→ℚ,quadricDiscriminant a≠0→
    {p : (Fin 2→ℚ)×(Fin 4→ℚ) | (∏ i,p.1 i)=1 ∧ (∏ i,p.2 i)=1 ∧ quadricDiagonalCoordinates p a=a}.Finite

def PfaffianFiniteDiagonalStabilizerInput : Prop :=
  ∀ a : Fin 50→ℚ,pfaffianDiscriminant a≠0→
    {p : (Fin 5→ℚ)×(Fin 5→ℚ) | (∏ i,p.1 i)=1 ∧ (∏ i,p.2 i)=1 ∧ pfaffianDiagonalCoordinates p a=a}.Finite

theorem quadricTorusDiscriminantStability (h : QuadricFiniteDiagonalStabilizerInput) :
    TorusDiscriminantStability (quadricDiscriminantPolynomial ℤ) quadricIntegerWeight := by
  apply torusStability_of_finite_cocharacter_kernel
  intro a ha
  rw [quadricDiscriminantPolynomial_map,quadricDiscriminantPolynomial_eval] at ha
  apply ((h a ha).preimage quadricRationalTorusPair_injective.injOn).subset
  intro l hl
  have hdet := quadricRationalTorusPair_det l
  refine ⟨hdet.1,hdet.2,?_⟩
  funext i
  rw [quadricRationalTorusPair_action]
  by_cases hz : a i=0
  · rw [hz,mul_zero]
  · rw [hl i hz,zpow_zero,one_mul]

theorem pfaffianTorusDiscriminantStability (h : PfaffianFiniteDiagonalStabilizerInput) :
    TorusDiscriminantStability pfaffianDiscriminantPolynomial pfaffianIntegerWeight := by
  apply torusStability_of_finite_cocharacter_kernel
  intro a ha
  rw [pfaffianDiscriminantPolynomial_eval] at ha
  apply ((h a ha).preimage pfaffianRationalTorusPair_injective.injOn).subset
  intro l hl
  have hdet := pfaffianRationalTorusPair_det l
  refine ⟨hdet.1,hdet.2,?_⟩
  funext i
  rw [pfaffianRationalTorusPair_action]
  by_cases hz : a i=0
  · rw [hz,mul_zero]
  · rw [hl i hz,zpow_zero,one_mul]

end SelmerRank
