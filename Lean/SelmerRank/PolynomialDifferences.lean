import SelmerRank.InvariantDualDerivative
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Polynomial divided differences, with bounds uniform in the base point. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical BigOperators
namespace SelmerRank.PolynomialDifferences

variable {I F : Type} [Fintype I] [Field F]
abbrev Poly (I F : Type) [Field F] := MvPolynomial I F

def Bounded (a : I → F) (p : Poly I F) (d : ℕ) : Prop :=
  p.totalDegree ≤ d ∧ ∃ u : I → Poly I F, (∀ i, (u i).totalDegree ≤ d) ∧
    (∀ x, (eval x) p - (eval a) p = ∑ i, (eval x) (u i) * (x i - a i)) ∧
    (∀ v, (eval₂ (inlHom F F) (dualVector a v) p).snd = ∑ i, (eval a) (u i) * v i)

variable {a : I → F} {p q : Poly I F} {d e : ℕ}

theorem Bounded.mono (h : Bounded a p d) (he : d ≤ e) : Bounded a p e := by
  obtain ⟨hd,u,hu,hx,hv⟩ := h
  exact ⟨hd.trans he,u,fun i => (hu i).trans he,hx,hv⟩

theorem const (a : I → F) (r : F) : Bounded a (C r) 0 := by
  refine ⟨by simp,fun _ => 0,by simp,by simp,by simp⟩

theorem var (a : I → F) (i : I) : Bounded a (X i) 1 := by
  refine ⟨by simp,fun j => if i=j then 1 else 0,fun j => ?_,fun x => ?_,fun v => ?_⟩
  · by_cases h : i=j <;> simp [h]
  · simp [apply_ite]
  · simp [dualVector,apply_ite]

theorem Bounded.add (hp : Bounded a p d) (hq : Bounded a q d) : Bounded a (p+q) d := by
  obtain ⟨hd,u,hu,hx,hv⟩ := hp
  obtain ⟨he,w,hw,hy,hs⟩ := hq
  refine ⟨(totalDegree_add p q).trans (max_le hd he),fun i => u i + w i,
    fun i => (totalDegree_add _ _).trans (max_le (hu i) (hw i)),fun x => ?_,fun v => ?_⟩
  · rw [map_add,map_add,add_sub_add_comm,hx,hy,←Finset.sum_add_distrib]
    simp only [map_add,add_mul]
  · rw [eval₂_add,snd_add,hv,hs,←Finset.sum_add_distrib]
    simp only [map_add,add_mul]

theorem Bounded.mul (hp : Bounded a p d) (hq : Bounded a q e) : Bounded a (p*q) (d+e) := by
  obtain ⟨hd,u,hu,hx,hv⟩ := hp
  obtain ⟨he,w,hw,hy,hs⟩ := hq
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hd he),
    fun i => u i * q + C (eval a p) * w i,fun i => ?_,fun x => ?_,fun v => ?_⟩
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hu i) he)
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (by simp) (hw i))
  · rw [map_mul,map_mul,show eval x p * eval x q - eval a p * eval a q =
        (eval x p - eval a p) * eval x q + eval a p * (eval x q - eval a q) by ring,hx,hy,
        Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_mul,map_mul,eval_C]
    ring
  · rw [eval₂_mul,snd_mul,eval_dualVector_fst,eval_dualVector_fst,hv,hs]
    change eval a p * _ + _ * eval a q = _
    rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_mul,map_mul,eval_C]
    ring

theorem Bounded.sub (hp : Bounded a p d) (hq : Bounded a q d) : Bounded a (p-q) d := by
  rw [sub_eq_add_neg,←neg_one_mul,show (-1:Poly I F) = C (-1) by simp]
  exact hp.add ((const a (-1)).mul hq |>.mono (by simp))

theorem sum {J : Type} (s : Finset J) (p : J → Poly I F) (h : ∀ j ∈ s, Bounded a (p j) d) :
    Bounded a (∑ j ∈ s, p j) d := by
  induction s using Finset.induction_on with
  | empty => simpa using (const a 0).mono (Nat.zero_le d)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem product {J : Type} (s : Finset J) (p : J → Poly I F) (h : ∀ j ∈ s, Bounded a (p j) d) :
    Bounded a (∏ j ∈ s, p j) (s.card*d) := by
  induction s using Finset.induction_on with
  | empty => simpa using const a 1
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,add_mul,one_mul,add_comm]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem determinant {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J (Poly I F))
    (h : ∀ i j, Bounded a (M i j) d) : Bounded a M.det (Fintype.card J * d) := by
  rw [Matrix.det_apply]
  apply sum
  intro σ _
  rw [Units.smul_def,zsmul_eq_mul,←map_intCast (C : F →+* Poly I F)]
  apply Bounded.mono ((const a _).mul (product Finset.univ (fun i => M (σ i) i) (fun i _ => h (σ i) i)))
  simp

theorem separator {J : Type} [Fintype J] (p : J → Poly I F)
    (hd : ∀ j, Bounded a (p j) d)
    (hs : ∀ v, (∀ j, (eval₂ (inlHom F F) (dualVector a v) (p j)).snd = 0) → v = 0) :
    ∃ f : Poly I F, f.totalDegree ≤ Fintype.card I * d ∧
      eval a f ≠ 0 ∧ ∀ x, x ≠ a → (∀ j, eval x (p j) = eval a (p j)) → eval x f = 0 := by
  choose w hw hz hv using fun j => (hd j).2
  let T : Matrix J I (Poly I F) := Matrix.of w
  let A := T.map (eval a)
  have hA : Function.Injective (Matrix.toLin' A) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v he
    apply hs v
    intro j
    rw [hv]
    exact congrFun he j
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hA)
  let B := l.toMatrix'
  have he : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    simpa [B] using hl
  let M := B.map C * T
  have hm (x : I → F) : M.map (eval x) = B * T.map (eval x) := by
    unfold M
    rw [Matrix.map_mul (f:=eval x)]
    congr 1
    ext i j
    exact eval_C (f:=x) (B i j)
  refine ⟨M.det,?_,?_,fun x hxa hx => ?_⟩
  · have hm' (i j : I) : (M i j).totalDegree ≤ d := by
      rw [show M = B.map C * T from rfl,Matrix.mul_apply]
      apply totalDegree_finsetSum_le
      intro k _
      apply (totalDegree_mul _ _).trans
      change (C (B i k) : Poly I F).totalDegree + (w k j).totalDegree ≤ d
      rw [totalDegree_C,zero_add]
      exact hw k j
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    rw [Units.smul_def]
    apply (totalDegree_smul_le _ _).trans
    apply (totalDegree_finsetProd _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm' (σ i) i)
  · rw [RingHom.map_det]
    change (M.map (eval a)).det ≠ 0
    rw [hm,show T.map (eval a) = A from rfl,he,det_one]
    exact one_ne_zero
  · rw [RingHom.map_det]
    change (M.map (eval x)).det = 0
    rw [hm]
    by_contra hn
    have hh : (T.map (eval x)) *ᵥ (x-a) = 0 := by
      funext j
      change (∑ i, eval x (w j i) * (x i - a i)) = 0
      rw [←hz,hx,sub_self]
    apply hxa
    apply sub_eq_zero.mp
    apply mulVec_injective_of_det_ne_zero hn
    rw [←mulVec_mulVec,hh,mulVec_zero,mulVec_zero]

def exponent (d : ℕ) (r : I → Fin (d+1)) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (r i).val)

theorem exponent_mem (p : Poly I F) (hd : p.totalDegree ≤ d) (k : I →₀ ℕ)
    (hk : p.coeff k ≠ 0) : ∃ r : I → Fin (d+1), exponent d r = k := by
  have he := (le_totalDegree (mem_support_iff.mpr hk)).trans hd
  have hb (i : I) : k i ≤ d := by
    by_cases hi : k i = 0
    · simp [hi]
    · exact (Finset.single_le_sum (f:=fun j => k j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)).trans he
  exact ⟨fun i => ⟨k i, Nat.lt_succ_of_le (hb i)⟩,Finsupp.ext fun _ => rfl⟩

theorem cardinality {O : Type} [Fintype O] (x : O → I → F)
    (f : O → Poly I F) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hdiag : ∀ i, eval (x i) (f i) ≠ 0)
    (hoff : ∀ i j, i ≠ j → eval (x j) (f i) = 0) :
    Fintype.card O ≤ (d+1) ^ Fintype.card I := by
  let col := fun i (r : I → Fin (d+1)) => (f i).coeff (exponent d r)
  have hi : LinearIndependent F col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let p := ∑ j, c j • f j
    have he : p = 0 := by
      ext k
      change p.coeff k = 0
      by_contra hn
      have hh : ∃ j, (f j).coeff k ≠ 0 := by
        by_contra! h
        apply hn
        simp [p,h]
      obtain ⟨j,hj⟩ := hh
      obtain ⟨r,rfl⟩ := exponent_mem _ (hd j) k hj
      have h := congrFun hc r
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,col] at h
      exact hn (by simpa only [p,coeff_sum,coeff_smul] using h)
    have h := congrArg (eval (x i)) he
    simp only [p,map_sum,map_zero,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C] at h
    rw [Finset.sum_eq_single i] at h
    · exact (mul_eq_zero.mp h).resolve_right (hdiag i)
    · intro j _ hj
      rw [hoff j i hj,mul_zero]
    · simp
  simpa [Module.finrank_pi,Fintype.card_fun] using hi.fintype_card_le_finrank

theorem simple_bound {J O : Type} [Fintype J] (p : J → Poly I F) (x : O → I → F)
    (hx : Function.Injective x) (hd : ∀ i j, Bounded (x i) (p j) d)
    (hf : ∀ i j k, eval (x i) (p k) = eval (x j) (p k))
    (hs : ∀ i v, (∀ j, (eval₂ (inlHom F F) (dualVector (x i) v) (p j)).snd = 0) → v = 0) :
    Finite O ∧ Nat.card O ≤ (Fintype.card I * d + 1) ^ Fintype.card I := by
  choose f hfdeg hdiag hsep using fun i => separator p (hd i) (hs i)
  have hcard {U : Type} [Fintype U] (e : U → O) (he : Function.Injective e) :
      Fintype.card U ≤ (Fintype.card I * d + 1) ^ Fintype.card I :=
    cardinality (x ∘ e) (f ∘ e) (fun i => hfdeg (e i)) (fun i => hdiag (e i))
      (fun i j hij => hsep (e i) (x (e j)) (fun h => hij (he (hx h.symm))) (hf (e j) (e i)))
  have ht : Finite O := by
    by_contra h
    let : Infinite O := not_finite_iff_infinite.mp h
    obtain ⟨s,hs'⟩ := Infinite.exists_subset_card_eq O ((Fintype.card I * d + 1) ^ Fintype.card I + 1)
    have he := hcard (fun i : s => i.val) Subtype.val_injective
    rw [Fintype.card_coe,hs'] at he
    exact Nat.not_succ_le_self _ he
  let : Fintype O := Fintype.ofFinite _
  exact ⟨ht,by rw [Nat.card_eq_fintype_card]; exact hcard id Function.injective_id⟩

end SelmerRank.PolynomialDifferences
