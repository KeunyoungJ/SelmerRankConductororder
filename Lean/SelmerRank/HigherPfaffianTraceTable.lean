import SelmerRank.HigherPfaffianTraceTensor
import SelmerRank.PfaffianSectionDerivativeTable

/-! The two marked indices leave a signed six-term sum. This formula permits a finite evaluation of the trace powers without enumerating all permutations of five indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open Equiv.Perm
variable {R : Type} [CommRing R]

theorem trace_perm_step {m : ℕ} (f : Equiv.Perm (Fin (m+2)) → R) :
    (∑ σ, (σ.sign.val : R) * f σ) =
      ∑ i : Fin (m+2), (-1:R)^i.val * ∑ τ : Equiv.Perm (Fin (m+1)),
        (τ.sign.val : R) * f (decomposeFin'Symm i τ) := by
  rw [← (decomposeFin' (n:=m)).symm.sum_comp,Fintype.sum_prod_type]
  simp [Finset.mul_sum,mul_assoc]

theorem trace_perm_three (f : Fin 3 → Fin 3 → Fin 3 → R) :
    (∑ σ : Equiv.Perm (Fin 3), (σ.sign.val : R) * f (σ 0) (σ 1) (σ 2)) =
      f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0 := by
  rw [trace_perm_step (m:=1)]
  simp_rw [trace_perm_step (m:=0)]
  change (∑ i : Fin 3, (-1:R)^i.val * ∑ j : Fin 2, (-1:R)^j.val * ∑ τ : Equiv.Perm (Fin 1),
    (τ.sign.val : R) * f i (i.succAbove j) (i.succAbove (j.succAbove (τ 0)))) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two,Fintype.sum_unique]
  norm_num [Fin.succAbove]
  ring


def traceSix (f : Fin 3 → Fin 3 → Fin 3 → R) : R :=
  f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0

theorem trace_contract_same (D : N → N → N → R) (i : N) :
    traceContract D (traceDelta i) (traceDelta i) = 0 := by
  unfold traceContract
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : i = σ 0
  · have he : i ≠ σ 1 := h ▸ σ.injective.ne (by decide : (0:N) ≠ 1)
    simp [traceDelta,he]
  · simp [traceDelta,h]

theorem trace_contract_complement (D : N → N → N → R) (i : N) (j : Fin 4) :
    let f := i.succAbove ∘ j.succAbove
    traceContract D (traceDelta i) (traceDelta (i.succAbove j)) =
      (-1:R)^i.val * (-1:R)^j.val * traceSix (fun a b c => D (f a) (f b) (f c)) := by
  intro f
  unfold traceContract traceSign
  rw [trace_perm_step (m:=3),Finset.sum_eq_single i]
  · simp only [decomposeFin'Symm_zero,traceDelta,ite_true,one_mul]
    rw [trace_perm_step (m:=2)]
    change (-1:R)^i.val * (∑ k : Fin 4, (-1:R)^k.val * ∑ τ : Equiv.Perm (Fin 3),
      (τ.sign.val : R) * ((if i.succAbove j = i.succAbove k then 1 else 0) *
        D (i.succAbove (k.succAbove (τ 0))) (i.succAbove (k.succAbove (τ 1))) (i.succAbove (k.succAbove (τ 2))))) = _
    rw [Finset.sum_eq_single j]
    · simp only [ite_true,one_mul]
      rw [←mul_assoc]
      exact congrArg (_ * ·) (trace_perm_three (fun a b c => D (f a) (f b) (f c)))
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro l _ hl
    simp [traceDelta,Ne.symm hl]
  · simp


def traceSumFive (f : N → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4

theorem trace_sum_five (f : N → ℤ) : (∑ i, f i) = traceSumFive f := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,traceSumFive]
  norm_num
  ring

def traceSectionValue (a b c r s : N) : ℤ :=
  traceSumFive fun i => traceSumFive fun j =>
    pfaffianSectionDerivativeTable 1 1 i a r *
      pfaffianCoordinateMatrices (SectionKernel.pfaffianSection 1 1) b i j *
      pfaffianSectionDerivativeTable 1 1 j c s

theorem trace_section_value (a b c r s : N) :
    traceOrdered (SectionKernel.pfaffianSection (1:ℤ) 1) a b c r s = traceSectionValue a b c r s := by
  simp only [traceOrdered,traceSectionValue,pfaffianSection_derivative_table,trace_sum_five]

def traceSectionEntry (i j r s : N) : ℤ :=
  if i = j then 0 else
    let k := Fin.ofNat 4 (if j < i then j.val else j.val - 1)
    let f := i.succAbove ∘ k.succAbove
    (-1:ℤ)^i.val * (-1:ℤ)^k.val * traceSix (fun a b c =>
      traceSectionValue (f a) (f b) (f c) r s + traceSectionValue (f a) (f b) (f c) s r)

theorem trace_section_entry (i j r s : N) :
    traceMatrix (SectionKernel.pfaffianSection (1:ℤ) 1) (i,r) (s,j) = traceSectionEntry i j r s := by
  change traceContract (fun a b c => traceHessian (SectionKernel.pfaffianSection (1:ℤ) 1) a b c r s)
    (traceDelta i) (traceDelta j) = _
  unfold traceSectionEntry
  split
  · next h => subst j; exact trace_contract_same _ _
  · next h =>
    let k := Fin.ofNat 4 (if j < i then j.val else j.val - 1)
    have he : j = i.succAbove k := by
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    rw [he,trace_contract_complement]
    simp only [traceHessian,trace_section_value]
    have hk (p : N) (q : Fin 4) : Fin.ofNat 4 (if p.succAbove q < p then (p.succAbove q).val else (p.succAbove q).val - 1) = q := by
      fin_cases p <;> fin_cases q <;> rfl
    rw [hk]

end SelmerRank.HigherRecord
