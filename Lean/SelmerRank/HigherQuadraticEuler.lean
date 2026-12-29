import SelmerRank.CubicDeterminant

/-! The degree-two Euler determinant bound. The row operation and common
pole estimate are those of CubicDeterminant, with two-element blocks here. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix Filter
open scoped Classical Topology

namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicDeterminant
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

private def cycle (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - x * (if i = j + 1 then 1 else 0)

private theorem det_cycle (x : ℝ) : (cycle x).det = 1 - x^2 := by
  rw [det_fin_two]
  norm_num [cycle,show (1 : Fin 2) + 1 = 0 from rfl]
  ring

section Nontrivial
variable (g : G) (hg : g^2 = 1) (hne : g ≠ 1)
local notation "Q" => G ⧸ Subgroup.zpowers g

omit [DecidableEq G] in
include hg hne in
private theorem card_blocks :
    Fintype.card G = Fintype.card Q * 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers g),
    Nat.card_zpowers,orderOf_eq_prime hg hne]

private def label (p : Fin 2 × Q) : G := g ^ p.1.val * Quotient.out p.2

omit [Fintype G] [DecidableEq G] in
private theorem class_label (p : Fin 2 × Q) :
    QuotientGroup.mk' (Subgroup.zpowers g) (label g p) = p.2 := by
  have h : QuotientGroup.mk' (Subgroup.zpowers g) g = 1 :=
    (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_zpowers g)
  rw [label,map_mul,map_pow,h,one_pow,one_mul]
  exact Quotient.out_eq _

omit [DecidableEq G] in
include hg hne in
private theorem label_bijective : Function.Bijective (label g) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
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
private theorem label_succ (j : Fin 2) (a : Q) : g * label g (j,a) = label g (j+1,a) := by
  change g * (g^j.val * Quotient.out a) = g^(j+1 : Fin 2).val * Quotient.out a
  rw [←mul_assoc]
  apply congrArg (· * Quotient.out a)
  fin_cases j
  · change g * g^0 = g^1
    rw [pow_zero,pow_one,mul_one]
  · change g * g^1 = g^0
    rw [←pow_succ',hg,pow_zero]

include hg hne in
theorem det_denominator_square (x : ℝ) :
    (denominator g x).det ^ 2 = (1 - x^2)^Fintype.card G := by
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
In the inert case it may be either trivial or of order two. -/
def Factor (g : G) (x c : ℝ) : Prop :=
  (g = 1 ∧ c = (1-x)^2) ∨ c = 1 - x^2

theorem local_bound (g : G) (hg : g^2 = 1) {x c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : Factor g x c) : |(denominator g x).det|^2 ≤ |c|^Fintype.card G := by
  have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have h₂ : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  by_cases he : g = 1
  · subst g
    rw [det_one_denominator,abs_of_nonneg (pow_nonneg h₁ _),←pow_mul,mul_comm, pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg h₁ _)
    rcases h with ⟨_,rfl⟩ | rfl
    · exact le_abs_self _
    · rw [abs_of_nonneg h₂]
      nlinarith [mul_nonneg hx h₁]
  · rw [← abs_pow,det_denominator_square g hg he,abs_pow]
    rw [h.resolve_left fun a => he a.1]

section Product
variable {ι : Type} (M : Finset ι → Matrix G G ℝ) (Z : Finset ι → ℝ)
  (g : ι → G) (x c : ι → ℝ)
  (hg : ∀ v, g v ^ 2 = 1) (hx : ∀ v, 0 ≤ x v) (hx' : ∀ v, x v ≤ 1)
  (hc : ∀ v, Factor (g v) (x v) (c v))
  (hM : ∀ (S : Finset ι) (v : ι), v ∉ S →
    M (insert v S) = denominator (g v) (x v) * M S)
  (hZ : ∀ (S : Finset ι) (v : ι), v ∉ S → Z (insert v S) = c v * Z S)

include hg hx hx' hc hM hZ in
/-- Removing finitely many Euler factors. No infinite matrix product is used. -/
theorem finite_bound (S : Finset ι) :
    |(M S).det|^2 * |Z ∅|^Fintype.card G ≤ |(M ∅).det|^2 * |Z S|^Fintype.card G := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | insert v S hv ih =>
    rw [hM S v hv,hZ S v hv,det_mul,abs_mul,abs_mul,mul_pow,mul_pow,mul_assoc,
      mul_left_comm (|(M ∅).det|^2)]
    exact mul_le_mul (local_bound (g v) (hg v) (hx v) (hx' v) (hc v)) ih
      (by positivity) (by positivity)

include hg hx hx' hc hM hZ in
/-- An Euler product lower bound from a finite elementary abelian quotient.
The partial sums are over ideals prime to each excluded prime in S.
The limit condition is the survival of the unit ideal alone. -/
theorem euler_bound
    (hm : Tendsto M atTop (𝓝 1)) (hz : Tendsto Z atTop (𝓝 1)) :
    |Z ∅|^Fintype.card G ≤ |(M ∅).det|^2 := by
  have hd : Tendsto (fun S => (M S).det) atTop (𝓝 1) := by
    have h : Continuous (fun A : Matrix G G ℝ => A.det) := continuous_id.matrix_det
    simpa only [Function.comp_def,det_one] using (h.tendsto 1).comp hm
  have h := le_of_tendsto_of_tendsto'
    ((hd.abs.pow 2).mul (tendsto_const_nhds (x:=|Z ∅|^Fintype.card G)))
    ((tendsto_const_nhds (x:=|(M ∅).det|^2)).mul (hz.abs.pow (Fintype.card G)))
    (finite_bound M Z g x c hg hx hx' hc hM hZ)
  simpa only [abs_one,one_pow,one_mul,mul_one] using h

end Product

/-- Compare the pole orders using only a common simple pole with a bounded
entrywise error, the positive zeta residue, and the determinant lower bound. -/
theorem card_le_two_of_pole
    (A : ℝ → Matrix G G ℝ) (Z p : ℝ → ℝ) (B r : ℝ) (hr : 0 < r)
    (hZ : Tendsto (fun s => (s-1) * Z s) (𝓝[>] 1) (𝓝 r))
    (hA : ∀ᶠ s in 𝓝[>] (1 : ℝ), |(s-1) * p s| ≤ B ∧ ∀ i j, |A s i j - p s| ≤ B)
    (hl : ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z s|^Fintype.card G ≤ |(A s).det|^2) :
    Fintype.card G ≤ 2 := by
  by_contra! h
  let n := Fintype.card G
  let C := (Fintype.card (Equiv.Perm G) : ℝ) * (2*B)^n
  have h₀ : n - 2 ≠ 0 := by unfold n; omega
  have hs : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using ht.sub_const 1
  have hlim : Tendsto (fun s : ℝ => (s-1)^(n-2) * C^2) (𝓝[>] 1) (𝓝 0) := by
    simpa only [zero_pow h₀,zero_mul] using (hs.pow (n-2)).mul_const (C^2)
  have hb : |r|^n ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hZ.abs.pow n) hlim
    filter_upwards [hA,hl,self_mem_nhdsWithin,hs.eventually (gt_mem_nhds zero_lt_one)] with s
      h₁ h₂ (hs₁ : 1 < s) (hs₂ : s-1 < 1)
    have hd : 0 ≤ s-1 := (sub_pos.mpr hs₁).le
    have hu : (s-1)*|(A s).det| ≤ C :=
      det_common_pole (A s) hd hs₂.le h₁.1 h₁.2
    calc
      |(s-1) * Z s|^n = (s-1)^n * |Z s|^n := by rw [abs_mul,abs_of_nonneg hd,mul_pow]
      _ ≤ (s-1)^n * |(A s).det|^2 := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hd _)
      _ = (s-1)^(n-2) * ((s-1)*|(A s).det|)^2 := by
        rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (show 2 ≤ n from h.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (pow_nonneg hd _)
  exact (pow_pos (abs_pos.mpr hr.ne') n).not_ge hb

/-- The finite index bound in terms of prime removal for the two series.
The recursion is entrywise so it can be checked by separating ideals
divisible by a single prime from the remaining ideals. -/
theorem index_bound {ι : Type} (M : ℝ → Finset ι → Matrix G G ℝ)
    (Z : ℝ → Finset ι → ℝ) (g : ι → G) (x c : ℝ → ι → ℝ)
    (hg : ∀ v, g v ^ 2 = 1)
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
      ∀ i j, |M s ∅ i j - p s| ≤ B) : Fintype.card G ≤ 2 := by
  apply card_le_two_of_pole (fun s => M s ∅) (fun s => Z s ∅) p B r hr hres hpole
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine euler_bound (M s) (Z s) g (x s) (c s) hg (fun v => (hx s hs v).1)
    (fun v => (hx s hs v).2) (hc s hs) ?_ (hZ s hs) (hm s hs) (hz s hs)
  intro S v hv
  ext i j
  rw [denominator_mul_apply,hM s hs S v hv]

end SelmerRank.HigherRecord.QuadraticEuler

