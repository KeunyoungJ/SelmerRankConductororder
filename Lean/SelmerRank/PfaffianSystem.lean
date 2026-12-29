import SelmerRank.RepresentationCentralBaseChange
import SelmerRank.PfaffianTorusWeights
import SelmerRank.PfaffianWeilTangent
import SelmerRank.MatrixSpanCentralAction
import SelmerRank.PolynomialDifferences
import SelmerRank.PfaffianTangentRegularity

/-! Polynomial system for a projective stabilizer chart. The gauge fixes one
entry of the congruence matrix. The character equation kills the remaining
trace direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators
namespace SelmerRank.PfaffianSystem
open PolynomialDifferences
abbrev Idx := Fin 5 × Fin 5
abbrev Var := Idx ⊕ Idx
abbrev Eqn := Fin 50 ⊕ Bool
abbrev M (F : Type) := Matrix (Fin 5) (Fin 5) F
abbrev PairM (F : Type) := M F × M F

def pair {R : Type} (x : Var → R) : PairM R :=
  (Matrix.of fun i j => x (.inl (i,j)),Matrix.of fun i j => x (.inr (i,j)))

def coord {R : Type} (g : PairM R) : Var → R :=
  Sum.elim (fun k => g.1 k.1 k.2) (fun k => g.2 k.1 k.2)

theorem pair_coord {R : Type} (g : PairM R) : pair (coord g) = g := rfl

theorem pair_inj {R : Type} : Function.Injective (pair (R:=R)) := by
  intro x y h
  funext i
  cases i with
  | inl j => exact congrFun (congrFun (congrArg Prod.fst h) j.1) j.2
  | inr j => exact congrFun (congrFun (congrArg Prod.snd h) j.1) j.2

def values {R : Type} [CommRing R] (b : Fin 50 → R) (k : Idx) (g : PairM R) : Eqn → R :=
  Sum.elim (fun i => (pfaffianActionMatrix g.1 g.2 *ᵥ b) i)
    (fun c => if c then g.1.det * g.2.det ^ 2 else g.2 k.1 k.2)

theorem values_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Fin 50 → R) (k : Idx) (g : PairM R) (i : Eqn) :
    φ (values b k g i) = values (φ ∘ b) k (g.1.map φ,g.2.map φ) i := by
  cases i with
  | inl i =>
    change φ ((pfaffianActionMatrix g.1 g.2 *ᵥ b) i) =
      (pfaffianActionMatrix (g.1.map φ) (g.2.map φ) *ᵥ (φ ∘ b)) i
    rw [←pfaffianActionMatrix_map]
    simp [mulVec,dotProduct,map_sum]
  | inr c => cases c <;> simp [values,RingHom.map_det]

variable {F : Type} [Field F]

def system (b : Fin 50 → F) (k : Idx) : Eqn → Poly Var F :=
  values (C ∘ b) k (pair X)

theorem evaluate (b : Fin 50 → F) (k : Idx) (x : Var → F) (i : Eqn) :
    eval x (system b k i) = values b k (pair x) i := by
  unfold system
  rw [values_map,show eval x ∘ C ∘ b = b from funext fun i => eval_C (b i)]
  have h : ((pair X).1.map (eval x),(pair X).2.map (eval x)) = pair x := by
    apply Prod.ext <;> ext j l <;> exact eval_X _
  rw [h]

theorem evaluate_dual (b : Fin 50 → F) (k : Idx) (x v : Var → F) (i : Eqn) :
    eval₂ (inlHom F F) (dualVector x v) (system b k i) =
      values (inlHom F F ∘ b) k
        (dualMatrix (pair x).1 (pair v).1,dualMatrix (pair x).2 (pair v).2) i := by
  unfold system
  change eval₂Hom (inlHom F F) (dualVector x v) _ = _
  rw [values_map]
  have h : eval₂Hom (inlHom F F) (dualVector x v) ∘ C ∘ b = inlHom F F ∘ b :=
    funext fun i => eval₂_C _ _ _
  rw [h]
  apply congrArg (fun g => values (inlHom F F ∘ b) k g i)
  apply Prod.ext <;> apply Matrix.ext <;> intro j l <;> exact eval₂_X (inlHom F F) (dualVector x v) _

theorem bounded_action (a : Var → F) (b : Fin 50 → F) (i : Fin 50) :
    Bounded a ((pfaffianActionMatrix (pair X).1 (pair X).2 *ᵥ (C ∘ b) : Fin 50 → Poly Var F) i) 3 := by
  rw [pfaffianActionMatrix_mulVec]
  simp only [matrixSpanPolynomial,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,transpose_apply]
  apply sum
  intro j _
  apply Bounded.mul (d:=2) (e:=1) _ (var a _)
  apply sum
  intro l _
  apply Bounded.mul (d:=1) (e:=1) (var a _) _
  apply sum
  intro m _
  have h := (var a (Sum.inl (m,(pfaffianTorusIndex i).1))).mul
    (const a (pfaffianCoordinateMatrices b m l j))
  rw [show pfaffianCoordinateMatrices (C ∘ b) m = (pfaffianCoordinateMatrices b m).map C from
    pfaffianCoordinateMatrices_map b C m,smul_eq_mul]
  exact h

theorem bounded (a : Var → F) (b : Fin 50 → F) (k : Idx) (i : Eqn) :
    Bounded a (system b k i) 15 := by
  cases i with
  | inl i => exact (bounded_action a b i).mono (by decide)
  | inr c =>
    cases c with
    | false => exact (var a (Sum.inr k)).mono (by decide)
    | true =>
      change Bounded a ((pair X).1.det * (pair X).2.det ^ 2) 15
      rw [pow_two]
      have h₁ := determinant (a:=a) (pair X).1 (d:=1) (fun i j => var a (Sum.inl (i,j)))
      have h₂ := determinant (a:=a) (pair X).2 (d:=1) (fun i j => var a (Sum.inr (i,j)))
      exact h₁.mul (h₂.mul h₂)

theorem dual_mul (g u : M F) :
    dualMatrix g (g * u) = g.map (inlHom F F) * dualMatrix 1 u := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · change g i j = dualMatrixFst (g.map (inlHom F F) * dualMatrix 1 u) i j
    rw [dualMatrixFst_mul,dualMatrix_fst,mul_one]
    rfl
  · change (g*u) i j = dualMatrixSnd (g.map (inlHom F F) * dualMatrix 1 u) i j
    rw [dualMatrixSnd_mul,dualMatrix_fst,dualMatrix_snd,mul_one]
    change (g*u) i j = (g*u+0) i j
    rw [add_zero]

theorem span_mul {R : Type} [CommRing R] (A : Fin 5 → M R) (g g' h h' : M R) :
    matrixSpanPolynomial (matrixSpanPolynomial A g h) g' h' =
      matrixSpanPolynomial A (g*g') (h*h') := by
  funext i
  unfold matrixSpanPolynomial
  have he : (∑ j,g' j i • (h.transpose*(∑ k,g k j • A k)*h))=
      h.transpose*(∑ k,(g*g') k i • A k)*h := by
    have hlin : (∑ j,g' j i • (∑ k,g k j • A k))=∑ k,(g*g') k i • A k := by
      simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul] using congrArg
      (fun B=>h.transpose*B*h) hlin
  rw [he,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem dual_action [CharZero F] (b : Fin 50 → F) (g z : PairM F)
    (he : pfaffianVectorTransform b g.1 g.2 = b) (i : Fin 50) :
    ((pfaffianActionMatrix (dualMatrix g.1 (g.1*z.1)) (dualMatrix g.2 (g.2*z.2)) *ᵥ
      (inlHom F F ∘ b)) i).snd = PfaffianWeilTangent.vec b z i := by
  rw [pfaffianActionMatrix_mulVec,dual_mul,dual_mul,←span_mul]
  have h : matrixSpanPolynomial (pfaffianCoordinateMatrices (inlHom F F ∘ b))
      (g.1.map (inlHom F F)) (g.2.map (inlHom F F)) =
      fun j => dualMatrix (pfaffianCoordinateMatrices b j) 0 := by
    funext j
    have ht := pfaffianVectorTransform_tensor b g.1 g.2
    rw [he] at ht
    change pfaffianCoordinateMatrices b = matrixSpanPolynomial (pfaffianCoordinateMatrices b) g.1 g.2 at ht
    have hd := matrixSpanPolynomial_map (inlHom F F) (pfaffianCoordinateMatrices b) g.1 g.2 j
    rw [←ht] at hd
    simp_rw [←pfaffianCoordinateMatrices_map] at hd
    refine hd.symm.trans ?_
    rw [pfaffianCoordinateMatrices_map]
    rfl
  rw [h]
  exact matrixSpan_dual _ _ _ _ _ _

theorem dual_character (g z : PairM F) (hd : g.1.det * g.2.det ^ 2 = 1) :
    ((dualMatrix g.1 (g.1*z.1)).det * (dualMatrix g.2 (g.2*z.2)).det ^ 2).snd =
      PfaffianWeilTangent.dχ z := by
  rw [dual_mul,dual_mul,det_mul,det_mul,mul_pow,
    show _ * _ * (_ * _) = _ from (mul_mul_mul_comm _ _ _ _)]
  have h (u : M F) : (u.map (inlHom F F)).det = inlHom F F u.det := (RingHom.map_det _ _).symm
  rw [h,h,←map_pow,←map_mul,hd,map_one,one_mul,mul_comm,
    PfaffianWeilTangent.tangent_character]
  simp

def Fix (b : Fin 50 → F) (g : PairM F) : Prop :=
  g.1.det * g.2.det ^ 2 = 1 ∧ pfaffianVectorTransform b g.1 g.2 = b

def Gauge (b : Fin 50 → F) (k : Idx) := {g : PairM F // Fix b g ∧ g.2 k.1 k.2 = 1}

theorem simple [CharZero F] (b : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix b).submatrix J id).det ≠ 0)
    (k : Idx) (g : Gauge b k) (v : Var → F)
    (hv : ∀ i, (eval₂ (inlHom F F) (dualVector (coord g.val) v) (system b k i)).snd = 0) :
    v = 0 := by
  have hn := mul_ne_zero_iff.mp (g.property.1.1.trans_ne one_ne_zero)
  have h₁ := isUnit_iff_ne_zero.mpr hn.1
  have h₂ := isUnit_iff_ne_zero.mpr (pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp hn.2)
  let z := (g.val.1⁻¹ * (pair v).1,g.val.2⁻¹ * (pair v).2)
  have he : g.val.1 * z.1 = (pair v).1 := mul_nonsing_inv_cancel_left _ _ h₁
  have hf : g.val.2 * z.2 = (pair v).2 := mul_nonsing_inv_cancel_left _ _ h₂
  have ht : PfaffianWeilTangent.dχ z = 0 := by
    rw [←dual_character g.val z g.property.1.1,he,hf]
    have hh := hv (.inr true)
    rw [evaluate_dual,pair_coord] at hh
    exact hh
  have hz : PfaffianWeilTangent.vec b z = 0 := by
    funext i
    rw [←dual_action b g.val z g.property.1.2,he,hf]
    have hh := hv (.inl i)
    rw [evaluate_dual,pair_coord] at hh
    exact hh
  obtain ⟨r,hr⟩ := PfaffianRegularity.kernel b J h z ht hz
  have hg := hv (.inr false)
  rw [evaluate_dual,pair_coord] at hg
  change (pair v).2 k.1 k.2 = 0 at hg
  rw [←hf,hr,Prod.smul_snd] at hg
  change (g.val.2 * (r • (1 : M F))) k.1 k.2 = 0 at hg
  rw [mul_smul_comm,mul_one,Matrix.smul_apply,g.property.2,smul_eq_mul,mul_one] at hg
  rw [hg,zero_smul] at hr
  apply pair_inj
  apply Prod.ext
  · rw [←he,hr,Prod.fst_zero,mul_zero]
    rfl
  · rw [←hf,hr,Prod.snd_zero,mul_zero]
    rfl

theorem count [CharZero F] (b : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix b).submatrix J id).det ≠ 0) (k : Idx) :
    Finite (Gauge b k) ∧ Nat.card (Gauge b k) ≤ 751 ^ 50 := by
  let x := fun g : Gauge b k => coord g.val
  have hi : Function.Injective x := by
    intro g u he
    exact Subtype.ext (congrArg pair he)
  have hf (g : Gauge b k) (i : Eqn) : eval (x g) (system b k i) =
      Sum.elim b (fun _ => 1) i := by
    rw [evaluate,show pair (x g) = g.val from rfl]
    cases i with
    | inl i =>
      change (pfaffianActionMatrix g.val.1 g.val.2 *ᵥ b) i = b i
      rw [pfaffianActionMatrix_field,g.property.1.2]
    | inr c =>
      cases c
      · exact g.property.2
      · exact g.property.1.1
  have hn := simple_bound (system b k) x hi (fun i => bounded (x i) b k)
    (fun i j l => (hf i l).trans (hf j l).symm) (simple b J h k)
  simpa [Var,Idx,Fintype.card_sum,Fintype.card_prod] using hn

theorem cover [CharZero F] (b : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix b).submatrix J id).det ≠ 0) :
    ∃ (S : Type) (_ : Fintype S), Fintype.card S ≤ 25 * 751 ^ 50 ∧
      ∃ (G H : S → M F), ∀ s t, s.det * t.det ^ 2 = 1 → pfaffianVectorTransform b s t = b →
        ∃ i : S, ∃ z w : F, z ≠ 0 ∧ w ≠ 0 ∧ s = z • G i ∧ t = w • H i := by
  let : ∀ k, Finite (Gauge b k) := fun k => (count b J h k).1
  let : ∀ k, Fintype (Gauge b k) := fun _ => Fintype.ofFinite _
  refine ⟨Σ k, Gauge b k,inferInstance,?_,fun i => i.2.val.1,fun i => i.2.val.2,?_⟩
  · rw [Fintype.card_sigma]
    have hc := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (count b J h k).2)
    simp only [Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hc
    exact hc
  intro s t hd he
  have ht : t.det ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),mul_zero] at hd
    exact zero_ne_one hd
  obtain ⟨i,j,hij⟩ := generalLinear_exists_nonzero_entry (GeneralLinearGroup.mkOfDetNeZero t ht)
  let r := t i j
  have hr : r ≠ 0 := hij
  let g := (r ^ 2 • s,r⁻¹ • t)
  have hg : Fix b g ∧ g.2 i j = 1 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (r ^ 2 • s).det * (r⁻¹ • t).det ^ 2 = 1
      rw [det_smul,det_smul,Fintype.card_fin,mul_pow,show _ * _ * (_ * _) = _ from
        (mul_mul_mul_comm _ _ _ _),hd,mul_one]
      field_simp
    · change pfaffianVectorTransform b (r ^ 2 • s) (r⁻¹ • t) = b
      simpa only [inv_inv,he] using pfaffianVectorTransform_central b s t r⁻¹ (inv_ne_zero hr)
    · exact inv_mul_cancel₀ hr
  refine ⟨⟨(i,j),⟨g,hg⟩⟩,(r^2)⁻¹,r,inv_ne_zero (pow_ne_zero _ hr),hr,?_,?_⟩
  · exact (inv_smul_smul₀ (pow_ne_zero _ hr) _).symm
  · exact (smul_inv_smul₀ hr _).symm

theorem transport [CharZero F] (a b : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix b).submatrix J id).det ≠ 0)
    (g l : M F) (hd : g.det * l.det ^ 2 = 1) (he : pfaffianVectorTransform a g l = b) :
    ∃ (S : Type) (_ : Fintype S), Fintype.card S ≤ 25 * 751 ^ 50 ∧
      ∃ (G H : S → M F), ∀ s t, s.det * t.det ^ 2 = 1 → pfaffianVectorTransform a s t = a →
        ∃ i : S, ∃ z w : F, z ≠ 0 ∧ w ≠ 0 ∧ s = z • G i ∧ t = w • H i := by
  obtain ⟨S,hS,hc,G,H,hfix⟩ := cover b J h
  refine ⟨S,hS,hc,fun i => g * G i * g⁻¹,fun i => l * H i * l⁻¹,fun s t hs ht => ?_⟩
  have hg : IsUnit g.det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)).1
  have hl : IsUnit l.det := isUnit_iff_ne_zero.mpr
    (pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)).2)
  have hy : pfaffianVectorTransform b g⁻¹ l⁻¹ = a := by
    rw [←he,pfaffianVectorTransform_mul,mul_nonsing_inv _ hg,mul_nonsing_inv _ hl,
      pfaffianVectorTransform_one]
  have hu₀ : pfaffianVectorTransform b (g⁻¹*s*g) (l⁻¹*t*l) = b := by
    rw [←pfaffianVectorTransform_mul,←pfaffianVectorTransform_mul,hy,ht,he]
  have hd₀ : (g⁻¹*s*g).det * (l⁻¹*t*l).det ^ 2 = 1 := by
    rw [det_mul,det_mul,det_mul,det_mul,mul_pow,mul_pow,
      show g⁻¹.det*s.det*g.det*(l⁻¹.det^2*t.det^2*l.det^2) =
        (g⁻¹.det*g.det)*(l⁻¹.det*l.det)^2*(s.det*t.det^2) by ring,
      det_nonsing_inv_mul_det _ hg,det_nonsing_inv_mul_det _ hl,hs,one_pow,mul_one,mul_one]
  obtain ⟨i,z,w,hz',hw',hG,hH⟩ := hfix _ _ hd₀ hu₀
  refine ⟨i,z,w,hz',hw',?_,?_⟩
  · rw [←smul_mul_assoc,←mul_smul_comm,←hG,←mul_assoc g,mul_nonsing_inv_cancel_left _ _ hg,
      mul_nonsing_inv_cancel_right _ _ hg]
  · rw [←smul_mul_assoc,←mul_smul_comm,←hH,←mul_assoc l,mul_nonsing_inv_cancel_left _ _ hl,
      mul_nonsing_inv_cancel_right _ _ hl]

open NumberField
open scoped NumberField

theorem smooth_cosets {K : Type} [Field K] [NumberField K]
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ,∀ (v : FinitePrime K),
      (30:LocalResidue v)≠0 → (1296:LocalResidue v)≠0 → (46656:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) →
      ∀ (a : Fin 50→LocalIntegers v),
      integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0 →
      Finite (smoothAdmissiblePfaffianCosets v hD a) ∧
      Nat.card (smoothAdmissiblePfaffianCosets v hD a)≤C := by
  obtain ⟨C,N,h⟩ := PfaffianTorus.smoothAdmissiblePfaffianCosets_card_actual (K:=K) hInv hD N₀
  obtain ⟨N',h'⟩ := PfaffianRegularity.arrival (K:=K) hInv hD N₀
  refine ⟨C*(25*751^50),max N N',fun v h₁ h₂ h₃ hq a ha => ?_⟩
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  by_cases hne : (smoothAdmissiblePfaffianCosets v hD a).Nonempty
  · obtain ⟨_,g,l,b,hd,he,hz,hs,_⟩ := hne
    obtain ⟨J,hJ⟩ := h' v h₁ h₂ h₃ ((le_max_right _ _).trans_lt hq) b hz hs
    obtain ⟨S,hS,hc,G,H,hfix⟩ := transport _ _ J hJ g l hd he
    obtain ⟨hf,hb⟩ := h v h₁ h₂ h₃ ((le_max_left _ _).trans_lt hq) a ha G H hfix
    exact ⟨hf,hb.trans (Nat.mul_le_mul_left _ hc)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨inferInstance,by simp⟩

end SelmerRank.PfaffianSystem
