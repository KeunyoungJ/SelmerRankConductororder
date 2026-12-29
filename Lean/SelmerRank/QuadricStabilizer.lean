import SelmerRank.QuadricPencil
import SelmerRank.QuadricExactOrderCusp

/-! A uniform projective cover of the character-one stabilizer of every
nonsingular pair of quadrics, over the field of definition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix MulOpposite MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.QuadricStabilizer
open QuadricPencil
variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem scalar_of_map {E : Type} [Field E] (j : F →+* E) (A B : GL (Fin 4) F)
    (r : E) (hr : r ≠ 0) (h : A.val.map j = r • B.val.map j) :
    ∃ c : F, c ≠ 0 ∧ A.val = c • B.val := by
  obtain ⟨i,k,hik⟩ := generalLinear_exists_nonzero_entry B
  let c := A.val i k / B.val i k
  have hc : j c = r := by
    unfold c
    rw [map_div₀,div_eq_iff ((map_ne_zero j).mpr hik)]
    exact congrFun (congrFun h i) k
  refine ⟨c,(map_ne_zero j).mp (hc.trans_ne hr),?_⟩
  ext a b
  apply j.injective
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,hc]
  exact congrFun (congrFun h a) b

theorem kernel_cover (Q P : Mat F) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ L : (Fin 4 → Bool) → Mat F, ∀ (H : GL (Fin 4) F) (r : F), r ≠ 0 →
      H.val.transpose * Q * H.val = r • Q → H.val.transpose * P * H.val = r • P →
      ∃ (b : Fin 4 → Bool) (c : F), c ≠ 0 ∧ H.val = c • L b := by
  let E := AlgebraicClosure F
  let j := algebraMap F E
  have hd' : (quadricResolventQuartic (Q.map j) (P.map j)).discInvariant ≠ 0 := by
    rw [←quadricResolventQuartic_map,BinaryQuartic.map_discInvariant]
    exact (map_ne_zero j).mpr hd
  obtain ⟨U,hu⟩ := kernel (Q.map j) (P.map j)
    (congrArg (fun X : Mat F => X.map j) hQ) (congrArg (fun X : Mat F => X.map j) hP) hd'
  let M := fun b : Fin 4 → Bool => U.val * diagonal (fun i => if b i then 1 else -1) * (U⁻¹).val
  let R := fun b (H : GL (Fin 4) F) => ∃ c : E, c ≠ 0 ∧ H.val.map j = c • M b
  let B := fun b => if h : ∃ H, R b H then h.choose else 1
  refine ⟨fun b => (B b).val,fun H r hr h₁ h₂ => ?_⟩
  have he (X : Mat F) (hx : H.val.transpose * X * H.val = r • X) :
      (H.val.map j).transpose * X.map j * H.val.map j = j r • X.map j := by
    change (H.val.transpose.map j) * X.map j * H.val.map j = _
    rw [←Matrix.map_mul (f:=j),←Matrix.map_mul (f:=j),hx]
    ext i k
    exact map_mul j _ _
  obtain ⟨b,c,hc,hm⟩ := hu (GeneralLinearGroup.map j H) (j r) ((map_ne_zero j).mpr hr)
    (he Q h₁) (he P h₂)
  have hex : ∃ H, R b H := ⟨H,c,hc,hm⟩
  have hb : R b (B b) := by rw [show B b = _ from dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨d,hd₀,he'⟩ := hb
  refine ⟨b,scalar_of_map j H (B b) (c/d) (div_ne_zero hc hd₀) ?_⟩
  rw [he',smul_smul,div_mul_cancel₀ _ hd₀]
  exact hm

abbrev Pair (F : Type) [Field F] := GL (Fin 2) F × GL (Fin 4) F

def Fixes (Q P : Mat F) (u : Pair F) : Prop :=
  u.1.val.det * u.2.val.det = 1 ∧ quadricPairTransform Q P u.1.val.transpose u.2.val = (Q,P)

theorem image (Q P : Mat F) (u : Pair F) (hu : Fixes Q P u) :
    op (ProjGenLinGroup.mk u.1) • quadricResolventQuartic Q P = quadricResolventQuartic Q P := by
  rw [quarticProjective_smul_mk]
  have he := quadricPairTransform_resolvent Q P u.1.val.transpose u.2.val
    (by rw [det_transpose]; exact hu.1)
  rw [hu.2,transpose_transpose] at he
  exact he.symm

omit [CharZero F] in
theorem scalar (g g' : GL (Fin 2) F) (h : ProjGenLinGroup.mk g = ProjGenLinGroup.mk g') :
    ∃ c : F, c ≠ 0 ∧ g.val = c • g'.val := by
  obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h.symm
  refine ⟨t,t.ne_zero,?_⟩
  ext i k
  rw [←ht,generalLinear_right_scalar_entry]
  rfl

omit [CharZero F] in
theorem fiber (Q P : Mat F) (u v : Pair F) (hu : Fixes Q P u) (hv : Fixes Q P v)
    (h : ProjGenLinGroup.mk u.1 = ProjGenLinGroup.mk v.1) :
    ∃ c : F, c ≠ 0 ∧ u.1.val = c • v.1.val ∧
      let H := v.2⁻¹ * u.2
      H.val.transpose * Q * H.val = c⁻¹ • Q ∧ H.val.transpose * P * H.val = c⁻¹ • P := by
  obtain ⟨c,hc,hg⟩ := scalar _ _ h
  let H := v.2⁻¹ * u.2
  have he : u.2.val = v.2.val * H.val := by
    change u.2.val = (v.2 * H).val
    simp [H]
  refine ⟨c,hc,hg,?_⟩
  have aux (X Y : Mat F) (h₁ : u.2.val.transpose * (c • Y) * u.2.val = X)
      (h₂ : v.2.val.transpose * Y * v.2.val = X) :
      H.val.transpose * X * H.val = c⁻¹ • X := by
    rw [he,transpose_mul,mul_smul_comm,smul_mul_assoc] at h₁
    rw [←h₁, inv_smul_smul₀ hc]
    calc
      _ = H.val.transpose * (v.2.val.transpose * Y * v.2.val) * H.val := by
        rw [h₂,←h₁]
      _ = _ := by simp only [mul_assoc]
  have h₁ := hu.2
  rw [hg,transpose_smul] at h₁
  have h₂ := hv.2
  constructor
  · apply aux Q (v.1.val.transpose 0 0 • Q + v.1.val.transpose 0 1 • P) _ (congrArg Prod.fst h₂)
    simpa only [quadricPairTransform,Matrix.smul_apply,smul_eq_mul,mul_smul,smul_add]
      using congrArg Prod.fst h₁
  · apply aux P (v.1.val.transpose 1 0 • Q + v.1.val.transpose 1 1 • P) _ (congrArg Prod.snd h₂)
    simpa only [quadricPairTransform,Matrix.smul_apply,smul_eq_mul,mul_smul,smul_add]
      using congrArg Prod.snd h₁

theorem cover (Q P : Mat F) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ (S : Type) (_ : Fintype S), Fintype.card S ≤ 64 ∧
      ∃ (G : S → Matrix (Fin 2) (Fin 2) F) (L : S → Mat F), ∀ u : Pair F, Fixes Q P u →
        ∃ i : S, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧ u.1.val = c • G i ∧ u.2.val = d • L i := by
  let f := quadricResolventQuartic Q P
  have hf : f.nonsingular := by
    have h := f.normalized_transform 1 (by simp)
    rw [BinaryQuartic.transform_one] at h
    exact h.2.2.mpr hd
  let A := stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f
  let : Finite A := (quarticProjectiveStabilizer_bound f hf).1
  let : Fintype A := Fintype.ofFinite _
  let R := fun (q : A) (u : Pair F) => Fixes Q P u ∧ op (ProjGenLinGroup.mk u.1) = q.val
  let v := fun q => if h : ∃ u, R q u then h.choose else 1
  obtain ⟨L,hL⟩ := kernel_cover Q P hQ hP hd
  refine ⟨A × (Fin 4 → Bool),inferInstance,?_,fun i => (v i.1).1.val,fun i => (v i.1).2.val * L i.2,?_⟩
  · rw [Fintype.card_prod,←Nat.card_eq_fintype_card, Fintype.card_fun]
    have h : Nat.card A ≤ 4 := quarticProjectiveStabilizer_card_le_four f hf
    simpa using Nat.mul_le_mul_right 16 h
  intro u hu
  let q : A := ⟨op (ProjGenLinGroup.mk u.1),image Q P u hu⟩
  have hex : ∃ y, R q y := ⟨u,hu,rfl⟩
  have hv : R q (v q) := by rw [show v q = _ from dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨c,hc,hg,h₁,h₂⟩ := fiber Q P u (v q) hu hv.1 (op_injective hv.2.symm)
  obtain ⟨b,d,hd₀,he⟩ := hL ((v q).2⁻¹ * u.2) c⁻¹ (inv_ne_zero hc) h₁ h₂
  refine ⟨(q,b),c,d,hc,hd₀,hg,?_⟩
  change u.2.val = d • ((v q).2.val * L b)
  rw [←mul_smul_comm,←he,←GeneralLinearGroup.coe_mul,mul_inv_cancel_left]

theorem vector_cover (a : Fin 20 → F) (hd : quadricDiscriminant a ≠ 0) :
    ∃ (S : Type) (_ : Fintype S), Fintype.card S ≤ 64 ∧
      ∃ (G : S → Matrix (Fin 2) (Fin 2) F) (L : S → Mat F), ∀ s t, s.det * t.det = 1 →
        quadricVectorTransform a s t = a →
        ∃ i : S, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧ s = c • G i ∧ t = d • L i := by
  obtain ⟨S,hS,hc,G,L,h⟩ := cover _ _ (quadricCoordinates_symmetric a).1
    (quadricCoordinates_symmetric a).2 hd
  refine ⟨S,hS,hc,G,L,fun s t he hs => ?_⟩
  have hn : s.det ≠ 0 ∧ t.det ≠ 0 := mul_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  apply h (GeneralLinearGroup.mkOfDetNeZero s hn.1,GeneralLinearGroup.mkOfDetNeZero t hn.2)
  refine ⟨he,?_⟩
  have hx : quadricCoordinates (quadricVectorTransform a s t) =
      quadricPairTransform (quadricCoordinates a).1 (quadricCoordinates a).2 s.transpose t := by
    change (quadricTensor (quadricVectorTransform a s t) 0,quadricTensor (quadricVectorTransform a s t) 1) =
      quadricPairTransform (quadricTensor a 0) (quadricTensor a 1) s.transpose t
    rw [matrixSpanTransform_quadric (quadricTensor a) s t,quadricVectorTransform_tensor]
  rw [hs] at hx
  exact hx.symm

open NumberField
open scoped NumberField

theorem smooth_cosets {K : Type} [Field K] [NumberField K] :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (24:LocalResidue w)≠0 → (331776:LocalResidue w)≠0 → (191102976:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 20→LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a≠0 →
      Finite (smoothAdmissibleQuadricCosets w a) ∧
      Nat.card (smoothAdmissibleQuadricCosets w a)≤C := by
  obtain ⟨C,N,h⟩ := QuadricTorus.smoothAdmissibleQuadricCosets_card_actual (K:=K)
  refine ⟨C*64,N,fun w h1 h2 h3 hw a ha => ?_⟩
  rw [quadricIntegralPolynomialValue_eq_disc] at ha
  have hd : quadricDiscriminant ((LocalIntegers w).subtype ∘ a) ≠ 0 := by
    change quadricDiscriminant (fun i => (LocalIntegers w).subtype (a i)) ≠ 0
    rw [←quadricDiscriminant_map a (LocalIntegers w).subtype]
    exact fun he => ha (Subtype.ext he)
  let : CharZero (LocalField w) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨S,hS,hc,G,L,hfix⟩ := vector_cover _ hd
  obtain ⟨hf,hb⟩ := h w h1 h2 h3 hw a (by rw [quadricIntegralPolynomialValue_eq_disc]; exact ha) G L hfix
  exact ⟨hf,hb.trans (Nat.mul_le_mul_left _ hc)⟩

end SelmerRank.QuadricStabilizer
