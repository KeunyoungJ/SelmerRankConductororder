import SelmerRank.WeilPairAction

/-! The actual local cosets U g correspond bijectively to the projective
matrix pairs in any specified arrival set. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
set_option Elab.async false
noncomputable section
open Matrix NumberField Set
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.WeilPairCoset
open WeilPairAction
variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}

abbrev Coset (U : Subgroup G) := Quotient (QuotientGroup.rightRel U)
def coset (U : Subgroup G) (g : G) : Coset U := Quotient.mk _ g

variable (v : FinitePrime K)
abbrev Codes (m n : ℕ) := LocalProjectiveMatrixCoset v m × LocalProjectiveMatrixCoset v n

def code (g : Mat m (LocalField v)) (h : Mat n (LocalField v)) : Codes v m n :=
  (Quotient.mk (localProjectiveMatrixSetoid v m) g,Quotient.mk (localProjectiveMatrixSetoid v n) h)

variable (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)

def IntegralModel : Prop :=
  ∀ q, q ∈ U ↔ ∃ x : N, localGL v (C.span x) ∧ localGL v (C.quad x) ∧ C.project x = q

theorem coset_eq (hU : IntegralModel v C U) (x y : N) :
    coset U (C.project x)⁻¹ = coset U (C.project y)⁻¹ ↔
      code v (C.span x) (C.quad x) = code v (C.span y) (C.quad y) := by
  rw [coset,coset,Quotient.eq,QuotientGroup.rightRel_apply,inv_inv,hU]
  constructor
  · rintro ⟨u,hu,hw,he⟩
    obtain ⟨t,ht⟩ := C.fiber (x:=x) (y:=y*u) (by rw [map_mul,he,mul_inv_cancel_left])
    rw [ht,C.span_center,C.quad_center,map_mul,map_mul]
    symm
    refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
    · exact ⟨_,pow_ne_zero 2 (inv_ne_zero t.ne_zero),_,hu,rfl⟩
    · exact ⟨_,t.ne_zero,_,hw,rfl⟩
  · intro he
    have h₁ : localProjectiveMatrixRel v (C.span y) (C.span x) :=
      Quotient.exact (congrArg Prod.fst he.symm)
    have h₂ : localProjectiveMatrixRel v (C.quad y) (C.quad x) :=
      Quotient.exact (congrArg Prod.snd he.symm)
    obtain ⟨t,ht,g,h,hg,hh,hd,hx,hy⟩ := constrainedPairCoset_of_projective v C.pos C.dim
      (C.span y) (C.span x) (C.quad y) (C.quad x) (C.character y) (C.character x) h₁ h₂
    obtain ⟨u,hu,hw⟩ := C.lift g h hd
    let z := Units.mk0 t ht
    have hxy : x = y*u*C.center z := by
      apply C.ext
      · rw [C.span_center,map_mul,hu]
        exact hx
      · rw [C.quad_center,map_mul,hw]
        exact hy
    exact ⟨u,hu.symm ▸ hg,hw.symm ▸ hh,by rw [hxy,map_mul,map_mul,C.project_center,mul_one,inv_mul_cancel_left]⟩

def encode (p : Coset U) : Codes v m n :=
  let x := C.inverseLift (Quotient.out p)
  code v (C.span x) (C.quad x)

theorem encode_project (hU : IntegralModel v C U) (x : N) :
    encode v C U (coset U (C.project x)⁻¹) = code v (C.span x) (C.quad x) := by
  apply (coset_eq v C U hU _ x).mp
  rw [C.project_inverseLift,inv_inv]
  exact Quotient.out_eq _

theorem encode_injective (hU : IntegralModel v C U) : Function.Injective (encode v C U) := by
  intro p q hp
  have he := (coset_eq v C U hU (C.inverseLift (Quotient.out p))
    (C.inverseLift (Quotient.out q))).mpr hp
  rw [C.project_inverseLift,C.project_inverseLift,inv_inv,inv_inv] at he
  exact (Quotient.out_eq p).symm.trans (he.trans (Quotient.out_eq q))

def arrivals (a : Fin d → LocalField v) (P : (Fin d → LocalField v) → Prop) : Set (Coset U) :=
  {p | ∃ g : G, P (C.act g a) ∧ coset U g = p}

def matrixArrivals (a : Fin d → LocalField v) (P : (Fin d → LocalField v) → Prop) :
    Set (Codes v m n) :=
  {p | ∃ g : Mat m (LocalField v), ∃ h : Mat n (LocalField v),
    g.det*h.det^k = 1 ∧ P (C.transform a g h) ∧ code v g h = p}

theorem encode_bijOn (hU : IntegralModel v C U) (a : Fin d → LocalField v)
    (P : (Fin d → LocalField v) → Prop) :
    BijOn (encode v C U) (arrivals v C U a P) (matrixArrivals v C a P) := by
  refine ⟨?_,(encode_injective v C U hU).injOn,?_⟩
  · rintro p ⟨g,hg,rfl⟩
    let x := C.inverseLift g
    refine ⟨C.span x,C.quad x,C.character x,hg,?_⟩
    have he := encode_project v C U hU (C.inverseLift g)
    rw [C.project_inverseLift,inv_inv] at he
    exact he.symm
  · rintro p ⟨g,h,hd,hp,rfl⟩
    obtain ⟨x,hg,hh⟩ := C.lift g h hd
    refine ⟨coset U (C.project x)⁻¹,⟨(C.project x)⁻¹,?_,rfl⟩,?_⟩
    · rw [C.act_project,hg,hh]
      exact hp
    · rw [encode_project v C U hU,hg,hh]

def arrivalEquiv (hU : IntegralModel v C U) (a : Fin d → LocalField v)
    (P : (Fin d → LocalField v) → Prop) :
    arrivals v C U a P ≃ matrixArrivals v C a P :=
  Set.BijOn.equiv _ (encode_bijOn v C U hU a P)

theorem transfer (hU : IntegralModel v C U) (a : Fin d → LocalField v)
    (P : (Fin d → LocalField v) → Prop) {M : ℕ}
    (h : Finite (matrixArrivals v C a P) ∧ Nat.card (matrixArrivals v C a P) ≤ M) :
    Finite (arrivals v C U a P) ∧ Nat.card (arrivals v C U a P) ≤ M := by
  let e := arrivalEquiv v C U hU a P
  let := h.1
  exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e).trans_le h.2⟩

end SelmerRank.WeilPairCoset
