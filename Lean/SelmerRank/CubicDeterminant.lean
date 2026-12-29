import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A real regular-representation determinant bound for an exponent-three
quotient of a ray class group. The proof uses one Euler factor at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix Filter
open scoped Classical Topology

namespace SelmerRank.CubicDeterminant
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Translation by a ray class on the basis of the real group algebra. -/
def translate (g : G) : Matrix G G ℝ :=
  Matrix.of fun i j => if i = g * j then 1 else 0

def denominator (g : G) (x : ℝ) : Matrix G G ℝ := 1 - x • translate g

omit [Fintype G] in
theorem translate_apply (g i j : G) :
    translate g i j = if i = g * j then 1 else 0 := rfl

omit [Fintype G] in
theorem denominator_apply (g : G) (x : ℝ) (i j : G) :
    denominator g x i j = (if i = j then 1 else 0) - x * (if i = g * j then 1 else 0) := by
  rw [denominator,Matrix.sub_apply,one_apply,Matrix.smul_apply,smul_eq_mul,translate_apply]

theorem det_one_denominator (x : ℝ) :
    (denominator (1 : G) x).det = (1-x)^Fintype.card G := by
  have h : translate (1 : G) = 1 := by
    ext i j
    rw [translate_apply,one_mul,one_apply]
  have he : (1 : Matrix G G ℝ) - x • 1 = (1-x) • (1 : Matrix G G ℝ) := by
    rw [sub_smul,one_smul]
  rw [denominator,h,he,det_smul,det_one,mul_one]

private def cycle (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - x * (if i = j + 1 then 1 else 0)

private theorem det_cycle (x : ℝ) : (cycle x).det = 1 - x^3 := by
  rw [det_fin_three]
  norm_num [cycle,show (2 : Fin 3) + 1 = 0 from rfl]
  ring

section Nontrivial
variable (g : G) (hg : g^3 = 1) (hne : g ≠ 1)
local notation "Q" => G ⧸ Subgroup.zpowers g

omit [DecidableEq G] in
include hg hne in
private theorem card_blocks :
    Fintype.card G = Fintype.card Q * 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers g),
    Nat.card_zpowers,orderOf_eq_prime hg hne]

private def label (p : Fin 3 × Q) : G := g ^ p.1.val * Quotient.out p.2

omit [Fintype G] [DecidableEq G] in
private theorem class_label (p : Fin 3 × Q) :
    QuotientGroup.mk' (Subgroup.zpowers g) (label g p) = p.2 := by
  have h : QuotientGroup.mk' (Subgroup.zpowers g) g = 1 :=
    (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_zpowers g)
  rw [label,map_mul,map_pow,h,one_pow,one_mul]
  exact Quotient.out_eq _

omit [DecidableEq G] in
include hg hne in
private theorem label_bijective : Function.Bijective (label g) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho := orderOf_eq_prime hg hne
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_prod,Fintype.card_fin,
    card_blocks g hg hne]
  refine ⟨?_,mul_comm _ _⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have hab : a = b := (class_label g (i,a)).symm.trans
    ((congrArg (QuotientGroup.mk' _) e).trans (class_label g (j,b)))
  subst b
  have hp : g^i.val = g^j.val := mul_right_cancel e
  have hi : i = j := Fin.ext (pow_injOn_Iio_orderOf (x:=g) (by rw [ho]; exact i.isLt)
    (by rw [ho]; exact j.isLt) hp)
  rw [hi]

omit [Fintype G] [DecidableEq G] in
include hg in
private theorem label_succ (j : Fin 3) (a : Q) : g * label g (j,a) = label g (j+1,a) := by
  change g * (g^j.val * Quotient.out a) = g^(j+1 : Fin 3).val * Quotient.out a
  rw [←mul_assoc]
  apply congrArg (· * Quotient.out a)
  fin_cases j
  · change g * g^0 = g^1
    rw [pow_zero,pow_one,mul_one]
  · change g * g^1 = g^2
    rw [pow_one,pow_two]
  · change g * g^2 = g^0
    rw [←pow_succ',hg,pow_zero]

include hg hne in
theorem det_denominator_cube (x : ℝ) :
    (denominator g x).det ^ 3 = (1 - x^3)^Fintype.card G := by
  let e := Equiv.ofBijective (label g) (label_bijective g hg hne)
  have he : (denominator g x).submatrix e e = blockDiagonal (fun _ : Q => cycle x) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have hs : g * e (j,b) = e (j+1,b) := label_succ g hg j b
    simp only [submatrix_apply,denominator_apply,hs,e.injective.eq_iff,
      Prod.mk.injEq,blockDiagonal_apply']
    by_cases hab : a = b
    · simp [hab,cycle]
    · simp [hab]
  rw [← det_submatrix_equiv_self e,he,det_blockDiagonal]
  simp only [det_cycle,Finset.prod_const,Finset.card_univ,←pow_mul]
  rw [card_blocks g hg hne]

end Nontrivial

/-- The two possibilities for the factor removed from the zeta function
upstairs. In the completely split case the prime class must be trivial.
In the inert case it may be either trivial or of order three. -/
def Factor (g : G) (x c : ℝ) : Prop :=
  (g = 1 ∧ c = (1-x)^3) ∨ c = 1 - x^3

theorem local_bound (g : G) (hg : g^3 = 1) {x c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : Factor g x c) : |(denominator g x).det|^3 ≤ |c|^Fintype.card G := by
  have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have h₃ : 0 ≤ 1-x^3 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  by_cases he : g = 1
  · subst g
    rw [det_one_denominator,abs_of_nonneg (pow_nonneg h₁ _),←pow_mul,mul_comm, pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg h₁ _)
    rcases h with ⟨_,rfl⟩ | rfl
    · exact le_abs_self _
    · rw [abs_of_nonneg h₃]
      nlinarith [mul_nonneg hx h₁]
  · rw [← abs_pow,det_denominator_cube g hg he,abs_pow]
    rw [h.resolve_left fun a => he a.1]

section Product
variable {ι : Type} (M : Finset ι → Matrix G G ℝ) (Z : Finset ι → ℝ)
  (g : ι → G) (x c : ι → ℝ)
  (hg : ∀ v, g v ^ 3 = 1) (hx : ∀ v, 0 ≤ x v) (hx' : ∀ v, x v ≤ 1)
  (hc : ∀ v, Factor (g v) (x v) (c v))
  (hM : ∀ (S : Finset ι) (v : ι), v ∉ S →
    M (insert v S) = denominator (g v) (x v) * M S)
  (hZ : ∀ (S : Finset ι) (v : ι), v ∉ S → Z (insert v S) = c v * Z S)

include hg hx hx' hc hM hZ in
/-- Removing finitely many Euler factors. No infinite matrix product is used. -/
theorem finite_bound (S : Finset ι) :
    |(M S).det|^3 * |Z ∅|^Fintype.card G ≤ |(M ∅).det|^3 * |Z S|^Fintype.card G := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | insert v S hv ih =>
    rw [hM S v hv,hZ S v hv,det_mul,abs_mul,abs_mul,mul_pow,mul_pow,mul_assoc,
      mul_left_comm (|(M ∅).det|^3)]
    exact mul_le_mul (local_bound (g v) (hg v) (hx v) (hx' v) (hc v)) ih
      (by positivity) (by positivity)

include hg hx hx' hc hM hZ in
/-- An Euler product lower bound from a finite elementary abelian quotient.
The partial sums are over ideals prime to each excluded prime in S.
The limit condition is the survival of the unit ideal alone. -/
theorem euler_bound
    (hm : Tendsto M atTop (𝓝 1)) (hz : Tendsto Z atTop (𝓝 1)) :
    |Z ∅|^Fintype.card G ≤ |(M ∅).det|^3 := by
  have hd : Tendsto (fun S => (M S).det) atTop (𝓝 1) := by
    have h : Continuous (fun A : Matrix G G ℝ => A.det) := continuous_id.matrix_det
    simpa only [Function.comp_def,det_one] using (h.tendsto 1).comp hm
  have h := le_of_tendsto_of_tendsto'
    ((hd.abs.pow 3).mul (tendsto_const_nhds (x:=|Z ∅|^Fintype.card G)))
    ((tendsto_const_nhds (x:=|(M ∅).det|^3)).mul (hz.abs.pow (Fintype.card G)))
    (finite_bound M Z g x c hg hx hx' hc hM hZ)
  simpa only [abs_one,one_pow,one_mul,mul_one] using h

end Product

theorem denominator_mul_apply (g : G) (x : ℝ) (A : Matrix G G ℝ) (i j : G) :
    (denominator g x * A) i j = A i j - x * A (g⁻¹ * i) j := by
  rw [denominator,sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply]
  congr 2
  rw [Finset.sum_eq_single (g⁻¹ * i)]
  · simp [translate_apply]
  · intro k _ hk
    have hne : i ≠ g * k := fun h => hk (inv_mul_eq_iff_eq_mul.mpr h).symm
    simp [translate_apply,hne]
  · simp

omit [CommGroup G] in
private theorem det_le (A : Matrix G G ℝ) (r : ℝ) (hr : ∀ i j, |A i j| ≤ r) :
    |A.det| ≤ Fintype.card (Equiv.Perm G) * r ^ Fintype.card G := by
  rw [det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm G, r ^ Fintype.card G := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      simpa only [Finset.prod_const,Finset.card_univ] using
        Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun i => |A (σ i) i|) (g:=fun _ => r)
          (fun _ _ => abs_nonneg _) (fun i _ => hr (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Subtract the first row from all the other rows, then rescale the
first row. Thus a common simple pole in the entries gives at most a simple
pole in the determinant. -/
theorem det_common_pole (A : Matrix G G ℝ) {d p B : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : |d*p| ≤ B) (h : ∀ i j, |A i j - p| ≤ B) :
    d * |A.det| ≤ Fintype.card (Equiv.Perm G) * (2*B) ^ Fintype.card G := by
  let c := fun i : G => if i = 1 then (0 : ℝ) else -1
  let D : Matrix G G ℝ := Matrix.of fun i j => A i j + c i * A 1 j
  have hD : D.det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const c 1 (ite_eq_left rfl) (fun _ _ => rfl)
  let E := D.updateRow 1 (d • D 1)
  have hE : E.det = d * A.det := by
    unfold E
    rw [det_updateRow_smul,updateRow_eq_self,hD]
  rw [←abs_of_nonneg hd,←abs_mul,←hE]
  apply det_le
  intro i j
  by_cases hi : i = 1
  · subst i
    have he : E 1 j = d*(A 1 j-p) + d*p := by
      simp [E,D,c]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hd,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hd').trans (h 1 j)) hp
  · have he : E i j = (A i j - p) - (A 1 j - p) := by
      simp [E,D,c,hi]
      ring
    rw [he,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h i j) (h 1 j))

/-- Compare the pole orders using only a common simple pole with a bounded
entrywise error, the positive zeta residue, and the determinant lower bound. -/
theorem card_le_three_of_pole
    (A : ℝ → Matrix G G ℝ) (Z p : ℝ → ℝ) (B r : ℝ) (hr : 0 < r)
    (hZ : Tendsto (fun s => (s-1) * Z s) (𝓝[>] 1) (𝓝 r))
    (hA : ∀ᶠ s in 𝓝[>] (1 : ℝ), |(s-1) * p s| ≤ B ∧ ∀ i j, |A s i j - p s| ≤ B)
    (hl : ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z s|^Fintype.card G ≤ |(A s).det|^3) :
    Fintype.card G ≤ 3 := by
  by_contra! h
  let n := Fintype.card G
  let C := (Fintype.card (Equiv.Perm G) : ℝ) * (2*B)^n
  have h₀ : n - 3 ≠ 0 := by unfold n; omega
  have hs : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using ht.sub_const 1
  have hlim : Tendsto (fun s : ℝ => (s-1)^(n-3) * C^3) (𝓝[>] 1) (𝓝 0) := by
    simpa only [zero_pow h₀,zero_mul] using (hs.pow (n-3)).mul_const (C^3)
  have hb : |r|^n ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hZ.abs.pow n) hlim
    filter_upwards [hA,hl,self_mem_nhdsWithin,hs.eventually (gt_mem_nhds zero_lt_one)] with s
      h₁ h₂ (hs₁ : 1 < s) (hs₂ : s-1 < 1)
    have hd : 0 ≤ s-1 := (sub_pos.mpr hs₁).le
    have hu : (s-1)*|(A s).det| ≤ C :=
      det_common_pole (A s) hd hs₂.le h₁.1 h₁.2
    calc
      |(s-1) * Z s|^n = (s-1)^n * |Z s|^n := by rw [abs_mul,abs_of_nonneg hd,mul_pow]
      _ ≤ (s-1)^n * |(A s).det|^3 := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hd _)
      _ = (s-1)^(n-3) * ((s-1)*|(A s).det|)^3 := by
        rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (show 3 ≤ n from h.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (pow_nonneg hd _)
  exact (pow_pos (abs_pos.mpr hr.ne') n).not_ge hb

/-- The finite index bound in terms of prime removal for the two series.
The recursion is entrywise so it can be checked by separating ideals
divisible by a single prime from the remaining ideals. -/
theorem index_bound {ι : Type} (M : ℝ → Finset ι → Matrix G G ℝ)
    (Z : ℝ → Finset ι → ℝ) (g : ι → G) (x c : ℝ → ι → ℝ)
    (hg : ∀ v, g v ^ 3 = 1)
    (hx : ∀ s : ℝ, 1 < s → ∀ v, 0 ≤ x s v ∧ x s v ≤ 1)
    (hc : ∀ s : ℝ, 1 < s → ∀ v, Factor (g v) (x s v) (c s v))
    (hM : ∀ s : ℝ, 1 < s → ∀ (S : Finset ι) (v : ι), v ∉ S → ∀ i j,
      M s (insert v S) i j = M s S i j - x s v * M s S ((g v)⁻¹ * i) j)
    (hZ : ∀ s : ℝ, 1 < s → ∀ (S : Finset ι) (v : ι), v ∉ S →
      Z s (insert v S) = c s v * Z s S)
    (hm : ∀ s : ℝ, 1 < s → Tendsto (M s) atTop (𝓝 1))
    (hz : ∀ s : ℝ, 1 < s → Tendsto (Z s) atTop (𝓝 1))
    (p : ℝ → ℝ) (B r : ℝ) (hr : 0 < r)
    (hres : Tendsto (fun s => (s-1) * Z s ∅) (𝓝[>] 1) (𝓝 r))
    (hpole : ∀ᶠ s in 𝓝[>] (1 : ℝ), |(s-1)*p s| ≤ B ∧
      ∀ i j, |M s ∅ i j - p s| ≤ B) : Fintype.card G ≤ 3 := by
  apply card_le_three_of_pole (fun s => M s ∅) (fun s => Z s ∅) p B r hr hres hpole
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine euler_bound (M s) (Z s) g (x s) (c s) hg (fun v => (hx s hs v).1)
    (fun v => (hx s hs v).2) (hc s hs) ?_ (hZ s hs) (hm s hs) (hz s hs)
  intro S v hv
  ext i j
  rw [denominator_mul_apply,hM s hs S v hv]

end SelmerRank.CubicDeterminant
