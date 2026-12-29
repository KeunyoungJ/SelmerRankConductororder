import SelmerRank.LocalMatrixResidue
import SelmerRank.LocalDensitySeries

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {n : ℕ}

def localProjectiveMatrixRel (g h : Matrix (Fin n) (Fin n) (LocalField v)) : Prop :=
  ∃ z : LocalField v,z≠0 ∧ ∃ w,localGL v w ∧ h=z • (g*w)

theorem localProjectiveMatrixRel_refl (g : Matrix (Fin n) (Fin n) (LocalField v)) :
    localProjectiveMatrixRel v g g := ⟨1,one_ne_zero,1,localGL_one v,by simp⟩

theorem localProjectiveMatrixRel_symm {g h : Matrix (Fin n) (Fin n) (LocalField v)}
    (he : localProjectiveMatrixRel v g h) : localProjectiveMatrixRel v h g := by
  obtain ⟨z,hz,w,hw,rfl⟩ := he
  refine ⟨z⁻¹,inv_ne_zero hz,w⁻¹,localGL_inv v hw,?_⟩
  rw [Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hz,one_smul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hw)),Matrix.mul_one]

theorem localProjectiveMatrixRel_trans {g h j : Matrix (Fin n) (Fin n) (LocalField v)}
    (he : localProjectiveMatrixRel v g h) (hh : localProjectiveMatrixRel v h j) :
    localProjectiveMatrixRel v g j := by
  obtain ⟨z,hz,w,hw,rfl⟩ := he
  obtain ⟨t,ht,u,hu,rfl⟩ := hh
  refine ⟨t*z,mul_ne_zero ht hz,w*u,localGL_mul v hw hu,?_⟩
  rw [Matrix.smul_mul,smul_smul,Matrix.mul_assoc]

def localProjectiveMatrixSetoid (n : ℕ) : Setoid (Matrix (Fin n) (Fin n) (LocalField v)) where
  r := localProjectiveMatrixRel v
  iseqv := ⟨localProjectiveMatrixRel_refl v,localProjectiveMatrixRel_symm v,localProjectiveMatrixRel_trans v⟩

abbrev LocalProjectiveMatrixCoset (v : FinitePrime K) (n : ℕ) := Quotient (localProjectiveMatrixSetoid v n)

/-- The actual cosets having a Cartan representative of bounded depth. -/
def boundedLocalProjectiveMatrixCosets (v : FinitePrime K) (n ν : ℕ) :
    Set (LocalProjectiveMatrixCoset v n) :=
  {q | ∃ (k : Fin n→Fin (ν+1)) (g : Matrix (Fin n) (Fin n) (LocalField v)),
    localGL v g ∧ Quotient.mk (localProjectiveMatrixSetoid v n) (g*localCartanDiagonal v (fun i=>(k i).val))=q}

theorem boundedLocalProjectiveMatrixCosets_card (n ν : ℕ) :
    Finite (boundedLocalProjectiveMatrixCosets v n ν) ∧
      Nat.card (boundedLocalProjectiveMatrixCosets v n ν)≤v.asIdeal.absNorm^((n+n*n)*ν) := by
  let S := boundedLocalProjectiveMatrixCosets v n ν
  let k := fun q : S=>q.property.choose
  let g := fun q : S=>q.property.choose_spec.choose
  have hg (q : S) : localGL v (g q) := q.property.choose_spec.choose_spec.1
  have he (q : S) : Quotient.mk (localProjectiveMatrixSetoid v n)
      (g q*localCartanDiagonal v (fun i=>(k q i).val))=q.val := q.property.choose_spec.choose_spec.2
  let T := (Fin n→Fin (ν+1)) × Matrix (Fin n) (Fin n) (LocalIntegers v ⧸ localResidueIdeal v ν)
  let code (q : S) : T := (k q,localMatrixResidue v ν (g q) (hg q))
  have hi : Function.Injective code := by
    intro q q' h
    have hk : k q=k q' := congrArg Prod.fst h
    have hr : localMatrixResidue v ν (g q) (hg q)=localMatrixResidue v ν (g q') (hg q') := congrArg Prod.snd h
    obtain ⟨w,hw,hw'⟩ := localMatrixResidue_conjugate v ν (fun i=>(k q i).val)
      (fun i=>Nat.le_of_lt_succ (k q i).isLt) (g q) (g q') (hg q) (hg q') hr
    apply Subtype.ext
    rw [← he q,← he q',← hk]
    apply Quotient.sound
    exact ⟨1,one_ne_zero,w,hw,by simpa using hw'⟩
  let := localResidueQuotient_finite v ν
  let : Finite S := Finite.of_injective code hi
  refine ⟨inferInstance,(Nat.card_le_card_of_injective code hi).trans ?_⟩
  let q := v.asIdeal.absNorm
  have hq : 2≤q := by
    have h : (2:ℝ)≤(q:ℝ) := primeNorm_two_le v
    exact_mod_cast h
  have hs : ∀ j : ℕ,j+1≤q^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      exact (show j+1+1≤(j+1)*q by nlinarith).trans (Nat.mul_le_mul_right q ih)
  change Nat.card ((Fin n→Fin (ν+1)) × (Fin n→Fin n→LocalIntegers v ⧸ localResidueIdeal v ν))≤_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,localResidueQuotient_card]
  calc
    _ ≤ (q^ν)^n*((q^ν)^n)^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hs ν) _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring

end SelmerRank
