import SelmerRank.HigherLocalWeight
import SelmerRank.QuarticLowDiscCosets

/-! In discriminant orders zero and one the binary quartic
resolvent forces the pencil change to be projectively integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance lowChar : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def resolvent {R : Type} [CommRing R] (x : Fin 20 → R) :=
  quadricResolventQuartic (quadricCoordinates x).1 (quadricCoordinates x).2

theorem resolvent_integral (x : Fin 20 → LocalIntegers v) :
    (resolvent ((LocalIntegers v).subtype ∘ x)).IsLocalIntegral v := by
  have h : resolvent ((LocalIntegers v).subtype ∘ x) =
      (resolvent x).map (LocalIntegers v).subtype := by
    unfold resolvent
    rw [show (LocalIntegers v).subtype ∘ x = (fun i => (LocalIntegers v).subtype (x i)) from rfl,
      quadricCoordinates_map,quadricResolventQuartic_map]
  rw [h]
  exact ⟨(resolvent x).a₀.property,(resolvent x).a₁.property,(resolvent x).a₂.property,
    (resolvent x).a₃.property,(resolvent x).a₄.property⟩

theorem resolvent_change (x : Fin 20 → LocalField v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hg : g.det*h.det = 1) :
    resolvent (quadricVectorTransform x g h) = (resolvent x).transform g := by
  have he : quadricCoordinates (quadricVectorTransform x g h) =
      quadricPairTransform (quadricCoordinates x).1 (quadricCoordinates x).2 g.transpose h := by
    change (quadricTensor (quadricVectorTransform x g h) 0,quadricTensor (quadricVectorTransform x g h) 1)=
      quadricPairTransform (quadricTensor x 0) (quadricTensor x 1) g.transpose h
    rw [matrixSpanTransform_quadric (quadricTensor x) g h,quadricVectorTransform_tensor]
  unfold resolvent
  rw [he,quadricPairTransform_resolvent _ _ _ _ (by rw [det_transpose]; exact hg),transpose_transpose]

theorem span_projective (x : Fin 20 → LocalIntegers v)
    (hx : quadricDiscriminant x ≠ 0) (ho : localNatOrder v (quadricDiscriminant x) ≤ 1)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hg : g.det*h.det = 1)
    (hi : localVectorIntegral v (quadricVectorTransform ((LocalIntegers v).subtype ∘ x) g h)) :
    localProjectiveMatrixRel v 1 g := by
  let φ := (LocalIntegers v).subtype
  let f := resolvent (φ ∘ x)
  have hf := resolvent_integral v x
  have hd : f.discInvariant ≠ 0 := by
    change quadricDiscriminant (φ ∘ x) ≠ 0
    rw [show φ ∘ x = (fun i => φ (x i)) from rfl,←quadricDiscriminant_map]
    exact (map_ne_zero_iff φ Subtype.val_injective).mpr hx
  have hl : (f.integralLift v hf).discInvariant = quadricDiscriminant x := by
    apply Subtype.val_injective
    rw [BinaryQuartic.integralLift_discInvariant]
    exact (quadricDiscriminant_map _ φ).symm
  have hfg : (f.transform g).IsLocalIntegral v := by
    rw [show f = _ from rfl,←resolvent_change v _ _ h hg]
    exact resolvent_integral v (fun i => ⟨_,hi i⟩)
  obtain ⟨z,k,hz,hk,u,w,hu,hw,hgw⟩ := quartic_cartan_twice_bound v f hf hd g
    (mul_ne_zero_iff.mp (hg.trans_ne one_ne_zero)).1 hfg
  rw [hl] at hk
  have hk0 : k = 0 := by omega
  rw [hk0,localUniformizerPow_zero] at hgw
  have hId : (!![1,0;0,1]:Matrix (Fin 2) (Fin 2) (LocalField v))=1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hId,Matrix.mul_one] at hgw
  exact ⟨z,hz,u*w,localGL2_mul v hu hw,by simpa only [Matrix.one_mul] using hgw⟩


theorem quadric_low_card (x : Fin 20 → LocalIntegers v)
    (hx : quadricDiscriminant x ≠ 0) (ho : localNatOrder v (quadricDiscriminant x) ≤ 1)
    (hp : ∀ (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
      g.det*h.det = 1 → localVectorIntegral v (quadricVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
      localProjectiveMatrixRel v 1 h) :
    Nat.card (admissibleQuadricCosets v x) = 1 := by
  let q : admissibleQuadricCosets v x := ⟨(Quotient.mk _ 1,Quotient.mk _ 1),
    ⟨1,1,by simp,by rw [quadricVectorTransform_one]; exact fun i => (x i).property,rfl⟩⟩
  have h (r : admissibleQuadricCosets v x) : r = q := by
    obtain ⟨g,k,hg,hk,he⟩ := r.property
    apply Subtype.ext
    rw [←he]
    exact Prod.ext (Quotient.sound (localProjectiveMatrixRel_symm v (span_projective v x hx ho g k hg hk)))
      (Quotient.sound (localProjectiveMatrixRel_symm v (hp g k hg hk)))
  let : Unique (admissibleQuadricCosets v x) := ⟨⟨q⟩,h⟩
  exact Nat.card_unique

theorem pfaffian_low_card (x : Fin 50 → LocalIntegers v)
    (hp : ∀ (g h : Matrix (Fin 5) (Fin 5) (LocalField v)), g.det*h.det^2 = 1 →
      localVectorIntegral v (pfaffianVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
      localProjectiveMatrixRel v 1 g ∧ localProjectiveMatrixRel v 1 h) :
    Nat.card (admissiblePfaffianCosets v x) = 1 := by
  let q : admissiblePfaffianCosets v x := ⟨(Quotient.mk _ 1,Quotient.mk _ 1),
    ⟨1,1,by simp,by rw [pfaffianVectorTransform_one]; exact fun i => (x i).property,rfl⟩⟩
  have h (r : admissiblePfaffianCosets v x) : r = q := by
    obtain ⟨g,k,hg,hk,he⟩ := r.property
    apply Subtype.ext
    rw [←he]
    obtain ⟨h₁,h₂⟩ := hp g k hg hk
    exact Prod.ext (Quotient.sound (localProjectiveMatrixRel_symm v h₁))
      (Quotient.sound (localProjectiveMatrixRel_symm v h₂))
  let : Unique (admissiblePfaffianCosets v x) := ⟨⟨q⟩,h⟩
  exact Nat.card_unique

end SelmerRank.HigherRecord
