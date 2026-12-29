import SelmerRank.DiscriminantPrimeFiber
import Mathlib.NumberTheory.Chebyshev

/-! Two-prime variance in a box of integral-basis coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Finset
open scoped Classical NumberField BigOperators

namespace SelmerRank.CubicVariance

section Coordinates
variable (K : Type) [Field K] [NumberField K]

abbrev Index := Fin 10 × Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def coords (x : Fin 10 → 𝓞 K) (i : Index K) : ℤ :=
  (NumberField.RingOfIntegers.basis K).repr (x i.1) i.2

theorem index_card : Fintype.card (Index K) = 10 * Module.finrank ℚ K := by
  rw [Fintype.card_prod,Fintype.card_fin,Module.finrank_eq_card_basis (integralBasis K)]

def coordsEquiv : (Fin 10 → 𝓞 K) ≃+ (Index K → ℤ) where
  toFun := coords K
  invFun z i := (NumberField.RingOfIntegers.basis K).equivFun.symm (fun j => z (i,j))
  left_inv x := by
    funext i
    exact (NumberField.RingOfIntegers.basis K).equivFun.symm_apply_apply (x i)
  right_inv z := by
    funext i
    exact congrFun ((NumberField.RingOfIntegers.basis K).equivFun.apply_symm_apply
      (fun j => z (i.1,j))) i.2
  map_add' x y := by ext i; simp [coords]

end Coordinates


structure Probe (I : Type) (p : ℕ) where
  Y : Type
  [group : AddCommGroup Y]
  [finite : Fintype Y]
  red : (I → ℤ) →+ Y
  onto : Function.Surjective red
  kill : ∀ y : Y, p • y = 0
  A : Finset Y
  sparse : 64 * A.card ≤ 63 * Fintype.card Y

attribute [instance] Probe.group Probe.finite

variable {I : Type} {p q n : ℕ}

def reduce (n : ℕ) (x : I → ℤ) : I → ZMod n := fun i => x i

namespace Probe
variable (a : Probe I p) (b : Probe I q)

def avg : ℝ := (a.A.card : ℝ) / Fintype.card a.Y
def center (y : a.Y) : ℝ := (if y ∈ a.A then 1 else 0) - a.avg

theorem avg_bounds : 0 ≤ a.avg ∧ a.avg ≤ 63/64 := by
  have h : (0:ℝ) < Fintype.card a.Y := by exact_mod_cast Fintype.card_pos
  have hs : (64:ℝ) * a.A.card ≤ 63 * Fintype.card a.Y := by exact_mod_cast a.sparse
  rw [avg]
  exact ⟨by positivity,(div_le_iff₀ h).mpr (by linarith)⟩

theorem abs_center (y : a.Y) : |a.center y| ≤ 1 := by
  obtain ⟨h,h'⟩ := a.avg_bounds
  rw [center,abs_le]
  split <;> constructor <;> linarith

theorem sum_center : ∑ y, a.center y = 0 := by
  have h : (0:ℝ) < Fintype.card a.Y := by exact_mod_cast Fintype.card_pos
  simp only [center,Finset.sum_sub_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,avg]
  field_simp
  simp

def lift (x : I → ZMod n) : a.Y := a.red (fun i => (x i).cast)

theorem lift_reduce (hn : p ∣ n) (x : I → ℤ) : a.lift (reduce n x) = a.red x := by
  let z : I → ℤ := fun i => ((reduce n x) i).cast
  have hd (i : I) : (n:ℤ) ∣ (z - x) i := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub]
    exact sub_eq_zero.mpr (ZMod.intCast_zmod_cast _)
  choose t ht using hd
  have he : z - x = n • t := by ext i; rw [ht,Pi.smul_apply,nsmul_eq_mul]
  change a.red z = a.red x
  rw [←sub_eq_zero,←map_sub,he,map_nsmul]
  obtain ⟨m,rfl⟩ := hn
  rw [mul_nsmul,a.kill,smul_zero]

theorem lift_add_reduce (hn : p ∣ n) (x : I → ℤ) (z : I → ZMod n) :
    a.lift (reduce n x + z) = a.red x + a.lift z := by
  let y : I → ℤ := fun i => (z i).cast
  have he : reduce n (x + y) = reduce n x + z := by
    ext i
    simp only [reduce,Pi.add_apply,Int.cast_add,y,ZMod.intCast_zmod_cast]
  rw [←he,a.lift_reduce hn,map_add]
  rfl

theorem joint_shift (h : p.Coprime q) (y : a.Y) :
    ∃ x : I → ℤ, a.red x = y ∧ b.red x = 0 := by
  obtain ⟨z,hz⟩ := a.onto (p.gcdB q • y)
  refine ⟨q • z,?_,by rw [map_nsmul,b.kill]⟩
  have he := Nat.gcd_eq_gcd_ab p q
  rw [h.gcd_eq_one,Nat.cast_one] at he
  have hh := congrArg (fun m : ℤ => m • y) he
  rw [one_smul,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,a.kill,zero_add] at hh
  rw [map_nsmul,hz]
  exact hh.symm

end Probe

namespace Probe
variable [Fintype I] (a : Probe I p) (b : Probe I q)

theorem joint_sum [NeZero n] (h : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n) :
    (∑ z : I → ZMod n, a.center (a.lift z) * b.center (b.lift z)) = 0 := by
  let f (z : I → ZMod n) := a.center (a.lift z) * b.center (b.lift z)
  have he (y : a.Y) : (∑ z, f z) =
      ∑ z : I → ZMod n, a.center (y + a.lift z) * b.center (b.lift z) := by
    obtain ⟨x,ha,hb⟩ := a.joint_shift b h y
    rw [←Equiv.sum_comp (Equiv.addLeft (reduce n x)) f]
    exact Finset.sum_congr rfl fun z _ => by
      simp only [f,Equiv.coe_addLeft,a.lift_add_reduce hp,b.lift_add_reduce hq,ha,hb,zero_add]
  have hsum : (Fintype.card a.Y : ℝ) * ∑ z, f z = 0 := by
    rw [←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
    refine (Finset.sum_congr rfl (fun y _ => he y)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [←Finset.sum_mul]
    have h' : (∑ y, a.center (y + a.lift z)) = 0 :=
      (Equiv.sum_comp (Equiv.addRight (a.lift z)) a.center).trans a.sum_center
    rw [h',zero_mul]
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

end Probe

variable [Fintype I]

def box (I : Type) [Fintype I] (m : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(m:ℤ)) (m:ℤ))

theorem box_card (m : ℕ) : (box I m).card = (2*m+1)^Fintype.card I := by
  rw [box,Fintype.card_piFinset]
  have h : (Finset.Icc (-(m:ℤ)) (m:ℤ)).card = 2*m+1 := by rw [Int.card_Icc]; omega
  simp [h]

theorem reduce_injective (m n : ℕ) (hn : 2*m+1 ≤ n) :
    Set.InjOn (reduce (I:=I) n) ↑(box I m) := by
  intro x hx y hy he
  funext i
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  have he' : (x i : ZMod n) = y i := congrFun he i
  apply add_right_cancel (b:= (m:ℤ))
  apply CharP.intCast_injOn_Ico (ZMod n) n
  · rw [Set.mem_Ico]; constructor <;> omega
  · rw [Set.mem_Ico]; constructor <;> omega
  · rw [Int.cast_add,Int.cast_add,he']

theorem covariance_mod (m : ℕ) (a : Probe I p) (b : Probe I q) (h : p.Coprime q)
    (hn : 2*m+1 ≤ n) (hp : p ∣ n) (hq : q ∣ n) :
    (∑ z ∈ box I m, a.center (a.red z) * b.center (b.red z)) ≤
      (n:ℝ)^Fintype.card I - ((box I m).card:ℝ) := by
  let : NeZero n := ⟨by omega⟩
  let f (z : I → ZMod n) := 1 + a.center (a.lift z) * b.center (b.lift z)
  have hf (z : I → ZMod n) : 0 ≤ f z := by
    have ha := a.abs_center (a.lift z)
    have hb := b.abs_center (b.lift z)
    have h' := (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
    rw [←abs_mul,abs_le] at h'
    dsimp only [f]
    linarith
  have he : ∑ z, f z = (n:ℝ)^Fintype.card I := by
    simp only [f,Finset.sum_add_distrib,a.joint_sum b h hp hq,add_zero,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,ZMod.card,Nat.cast_pow]
  rw [le_sub_iff_add_le',←he]
  have hh : ((box I m).card : ℝ) = ∑ _ ∈ box I m, (1:ℝ) := by simp
  rw [hh,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum_of_injOn (reduce n) (reduce_injective m n hn) (Finset.subset_univ _)
    (fun z _ => ?_) (fun z _ _ => hf z)
  simp only [f,a.lift_reduce hp,b.lift_reduce hq,le_refl]

theorem enlarge_pow {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 1 ≤ t)
    (hs : t * (y-x) ≤ x) (r : ℕ) :
    t * (y^r - x^r) ≤ (2*x)^r := by
  have hy : y ≤ 2*x := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hxy)]
  have hy' := hx.trans hxy
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      _ = t*(y-x)*y^r + x*(t*(y^r-x^r)) := by ring
      _ ≤ x*(2*x)^r + x*(2*x)^r := by gcongr
      _ = _ := by ring

theorem covariance (m : ℕ) (a : Probe I p) (b : Probe I q)
    (h : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    {t : ℝ} (ht : 1 ≤ t) (hs : t * (p:ℝ) * q ≤ 2*(m:ℝ)+1) :
    t * (∑ z ∈ box I m, a.center (a.red z) * b.center (b.red z)) ≤
      (2*(2*(m:ℝ)+1))^Fintype.card I := by
  let d := 2*m+1
  let e := p*q
  let n := e*(d/e+1)
  have he : 0 < e := Nat.mul_pos hp hq
  have hn : d ≤ n := by
    have h₁ := Nat.mod_add_div d e
    have h₂ := Nat.mod_lt d he
    dsimp only [n]
    rw [mul_add,mul_one]
    omega
  have hn' : n ≤ d + e := by
    dsimp only [n]
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le d e) _
  have h1 : (2*(m:ℝ)+1) ≤ n := by exact_mod_cast hn
  have h2 : (n:ℝ) ≤ 2*(m:ℝ)+1 + p*q := by exact_mod_cast hn'
  have h3 : t*((n:ℝ)-(2*(m:ℝ)+1)) ≤ 2*(m:ℝ)+1 := by
    rw [mul_assoc] at hs
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h2) (by linarith : 0 ≤ t)).trans hs
  have h4 := covariance_mod m a b h hn
    (dvd_mul_of_dvd_left (dvd_mul_right p q) _) (dvd_mul_of_dvd_left (dvd_mul_left q p) _)
  rw [box_card] at h4
  push_cast at h4
  exact (mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ t)).trans
    (enlarge_pow (by positivity) h1 ht h3 _)

theorem diagonal (m : ℕ) (a : Probe I p) :
    (∑ z ∈ box I m, a.center (a.red z) * a.center (a.red z)) ≤
      (2*(2*(m:ℝ)+1))^Fintype.card I := by
  calc
    _ ≤ ∑ _ ∈ box I m, (1:ℝ) := Finset.sum_le_sum fun z _ => by
      have h := a.abs_center (a.red z)
      rw [←sq,←sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,box_card]
      push_cast
      gcongr
      linarith

section Moment
variable (m : ℕ) (P : Finset ℕ) (a : ∀ p : P, Probe I p.val)
    (hP : ∀ p : P, p.val.Prime)
    {t : ℝ} (ht : 1 ≤ t) (hm : ∀ p q : P, t * (p.val:ℝ) * q.val ≤ 2*(m:ℝ)+1)
    (hcard : t ≤ 16*(P.card:ℝ))

def score (z : I → ℤ) (p : P) : ℝ := (a p).center ((a p).red z)

include ht hm hP in
theorem score_cov (p q : P) :
    let E := (2*(2*(m:ℝ)+1))^Fintype.card I
    t * (∑ z ∈ box I m, score P a z p * score P a z q) ≤ E + if p = q then t*E else 0 := by
  intro E
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl]
    exact (mul_le_mul_of_nonneg_left (diagonal m (a p)) (by linarith : 0 ≤ t)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right h,add_zero]
  have hc : p.val.Coprime q.val :=
    (hP p).coprime_iff_not_dvd.mpr (fun hd =>
      h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hP p) (hP q)).mp hd)))
  exact covariance m (a p) (a q) hc (hP p).pos (hP q).pos ht (hm p q)

include ht hm hP hcard in
theorem second_moment :
    t * (∑ z ∈ box I m, (∑ p, score P a z p)^2) ≤
      17 * (P.card:ℝ)^2 * (2*(2*(m:ℝ)+1))^Fintype.card I := by
  let E := (2*(2*(m:ℝ)+1))^Fintype.card I
  calc
    _ = ∑ p : P, ∑ q : P, t * ∑ z ∈ box I m, score P a z p * score P a z q := by
      simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ p : P, ∑ q : P, (E + if p = q then t*E else 0) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => score_cov m P a hP ht hm p q
    _ = (P.card:ℝ) * (P.card*E + t*E) := by simp [Finset.sum_add_distrib,mul_add]
    _ ≤ (P.card:ℝ) * (P.card*E + (16*P.card)*E) := by gcongr
    _ = _ := by unfold E; ring

include ht hm hP hcard in
theorem variance_bound (T : Finset (I → ℤ)) (hT : T ⊆ box I m)
    (hbad : ∀ z ∈ T, ∀ p : P, (a p).red z ∈ (a p).A) :
    t * (T.card:ℝ) ≤ 69632 * (2*(2*(m:ℝ)+1))^Fintype.card I := by
  have hp : (0:ℝ) < P.card := by linarith
  have hlo (z) (hz : z ∈ T) : ((P.card:ℝ)/64)^2 ≤ (∑ p, score P a z p)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = ∑ _ : P, (1:ℝ)/64 := by simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum fun p _ => by
        rw [score,Probe.center,ite_eq_left (hbad z hz p)]
        linarith [(a p).avg_bounds.2]
  have hle := (Finset.sum_le_sum hlo).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hT (fun z _ _ => sq_nonneg _))
  rw [Finset.sum_const,nsmul_eq_mul] at hle
  have h := (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ t)).trans
    (second_moment m P a hP ht hm hcard)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P.card:ℝ)^2)
  linarith

end Moment

def primes (L : ℕ) (t : ℝ) := Nat.primesLE ⌊t^2⌋₊ \ Finset.range L

theorem mem_primes (L : ℕ) (t : ℝ) {p : ℕ} (hp : p ∈ primes L t) :
    p.Prime ∧ L ≤ p ∧ (p:ℝ) ≤ t^2 := by
  rw [primes,Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_range,not_lt] at hp
  exact ⟨hp.1.2,hp.2,(Nat.le_floor_iff (sq_nonneg t)).mp hp.1.1⟩

theorem many_primes (L : ℕ) {t : ℝ} (ht : 16*(L:ℝ)+32 ≤ t) :
    t ≤ 16*((primes L t).card:ℝ) := by
  have ht' : 32 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have ht₀ : 0 < t := by linarith
  have ht₂ : 1 < t^2 := by nlinarith
  have hlog : Real.log (t^2) ≤ 2*t := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos ht₀]
  have hlog' : Real.log (t^2+2) ≤ 4*t := by
    apply (Real.log_le_log (by positivity) (show t^2+2 ≤ (2*t)^2 by nlinarith)).trans
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*t)]
  have h₂ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpi : t/8 ≤ (Nat.primeCounting ⌊t^2⌋₊ : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge' ht₂)
    rw [le_div_iff₀ (Real.log_pos ht₂)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht₂.le),
      mul_le_mul_of_nonneg_left hlog ht₀.le]
  have hsub : Nat.primesLE ⌊t^2⌋₊ ⊆ primes L t ∪ Finset.range L := by
    intro p hp
    by_cases h : p ∈ Finset.range L
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at hc
  have hc' : (Nat.primeCounting ⌊t^2⌋₊ : ℝ) ≤ (primes L t).card + (L:ℝ) := by exact_mod_cast hc
  linarith

theorem integer_bound (I : Type) [Fintype I] (L : ℕ)
    (B : ℝ) (hB : 1 ≤ B) (T : Finset (I → ℤ))
    (hbox : ∀ x ∈ T, ∀ i, |(x i:ℝ)| ≤ B)
    (hprobe : ∀ p : ℕ, p.Prime → L ≤ p → (p:ℝ) ≤ B^(1/4:ℝ) →
      ∃ a : Probe I p, ∀ x ∈ T, a.red x ∈ a.A) :
    (T.card:ℝ) ≤ ((69632 + 16*(L:ℝ) + 32) * 6^Fintype.card I) *
      B^((Fintype.card I:ℝ) - 1/8) := by
  let t := B^(1/8:ℝ)
  let P := primes L t
  let m := ⌊B⌋₊
  let W := 2*(2*(m:ℝ)+1)
  have hB₀ := zero_lt_one.trans_le hB
  have ht : 1 ≤ t := Real.one_le_rpow hB (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have he : t^2 = B^(1/4:ℝ) := by
    rw [show t = B^(1/8:ℝ) from rfl,←Real.rpow_mul_natCast hB₀.le]
    norm_num
  have he' : t^8 = B := by
    rw [show t = B^(1/8:ℝ) from rfl,←Real.rpow_mul_natCast hB₀.le]
    norm_num
  have hW : W ≤ 6*B := by
    dsimp only [W,m]
    linarith [Nat.floor_le hB₀.le]
  have hW₀ : 0 ≤ W := by positivity
  have hT : T ⊆ box I m := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : (x i).natAbs ≤ m := (Nat.le_floor_iff hB₀.le).mpr (by
      simpa using hbox x hx i)
    omega
  have main : t * (T.card:ℝ) ≤ (69632 + 16*(L:ℝ) + 32) * W^Fintype.card I := by
    by_cases h : 16*(L:ℝ)+32 ≤ t
    · have hq (p : P) := mem_primes L t p.property
      choose a ha using fun p : P => hprobe p.val (hq p).1 (hq p).2.1 ((hq p).2.2.trans_eq he)
      have hm (p q : P) : t * (p.val:ℝ) * q.val ≤ 2*(m:ℝ)+1 := by
        calc
          _ ≤ t * t^2 * t^2 := by gcongr; exact (hq p).2.2; exact (hq q).2.2
          _ = t^5 := by ring
          _ ≤ t^8 := pow_le_pow_right₀ ht (by decide)
          _ ≤ _ := by rw [he']; dsimp only [m]; linarith [Nat.lt_floor_add_one B]
      exact (variance_bound m P a (fun p => (hq p).1) ht hm (many_primes L h)
        T hT (fun z hz p => ha p z hz)).trans
          (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
    · have hc : (T.card:ℝ) ≤ W^Fintype.card I := by
        have hl : (T.card:ℝ) ≤ (box I m).card := Nat.cast_le.mpr (Finset.card_le_card hT)
        rw [box_card] at hl
        push_cast at hl
        exact hl.trans (pow_le_pow_left₀ (by positivity) (by dsimp only [W]; linarith) _)
      exact mul_le_mul (by linarith) hc (by positivity) (by positivity)
  rw [Real.rpow_sub hB₀,Real.rpow_natCast,←mul_div_assoc,le_div_iff₀ ht',mul_comm]
  refine main.trans ?_
  rw [mul_assoc,←mul_pow]
  gcongr

section Integral
variable (K : Type) [Field K] [NumberField K]

def reduction (v : FinitePrime K) :
    (Index K → ℤ) →+ (Fin 10 → (𝓞 K ⧸ v.asIdeal)) where
  toFun z i := Ideal.Quotient.mk v.asIdeal ((coordsEquiv K).symm z i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem reduction_coords (v : FinitePrime K) (x : Fin 10 → 𝓞 K) :
    reduction K v (coords K x) = fun i => Ideal.Quotient.mk v.asIdeal (x i) := by
  change reduction K v (coordsEquiv K x) = _
  ext i
  simp [reduction]

theorem reduction_surjective (v : FinitePrime K) : Function.Surjective (reduction K v) := by
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨coords K x,(reduction_coords K v x).trans (funext hx)⟩

theorem reduction_probe (v : FinitePrime K) (hp : (p:𝓞 K) ∈ v.asIdeal)
    (A : Set (Fin 10 → (𝓞 K ⧸ v.asIdeal)))
    (hA : 64*A.ncard ≤ 63*(Nat.card (𝓞 K ⧸ v.asIdeal))^10) (T : Finset (Fin 10 → 𝓞 K))
    (hT : ∀ x ∈ T, (fun i => Ideal.Quotient.mk v.asIdeal (x i)) ∈ A) :
    ∃ a : Probe (Index K) p, ∀ z ∈ T.image (coords K), a.red z ∈ a.A := by
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Finite.of_equiv (LocalResidue v) (localResidueFieldEquiv v).symm.toEquiv
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hz : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
    rw [←map_natCast (Ideal.Quotient.mk v.asIdeal),Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hk (y : Fin 10 → (𝓞 K ⧸ v.asIdeal)) : p • y = 0 := by
    ext i
    rw [Pi.smul_apply,nsmul_eq_mul,hz,zero_mul,Pi.zero_apply]
  have hs : 64*A.toFinset.card ≤ 63*Fintype.card (Fin 10 → (𝓞 K ⧸ v.asIdeal)) := by
    rw [Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card]
    rw [←Set.ncard_eq_toFinset_card']
    exact hA
  refine ⟨⟨_,reduction K v,reduction_surjective K v,hk,A.toFinset,hs⟩,?_⟩
  intro z hz'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz'
  change reduction K v (coords K x) ∈ A.toFinset
  rw [Set.mem_toFinset,reduction_coords]
  exact hT x hx

/-- One residue field above each rational prime suffices. The
constant depends on the degree and the fixed lower cutoff only. -/
theorem integral_bound (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ T : Finset (Fin 10 → 𝓞 K),
      (∀ x ∈ T, ∀ i, |(coords K x i : ℝ)| ≤ B) →
      (∀ p : ℕ, p.Prime → L ≤ p → (p:ℝ) ≤ B^(1/4:ℝ) →
        ∃ v : FinitePrime K, (p:𝓞 K) ∈ v.asIdeal ∧
        ∃ A : Set (Fin 10 → (𝓞 K ⧸ v.asIdeal)),
          64*A.ncard ≤ 63*(Nat.card (𝓞 K ⧸ v.asIdeal))^10 ∧
          ∀ x ∈ T, (fun i => Ideal.Quotient.mk v.asIdeal (x i)) ∈ A) →
      (T.card:ℝ) ≤ C * B^(10*(Module.finrank ℚ K:ℝ) - 1/8:ℝ) := by
  refine ⟨(69632 + 16*(L:ℝ) + 32) * 6^Fintype.card (Index K),by positivity,?_⟩
  intro B hB T hT h
  have hb (z) (hz : z ∈ T.image (coords K)) (i) : |(z i : ℝ)| ≤ B := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hT x hx i
  have hq (p : ℕ) (hp : p.Prime) (hl : L ≤ p) (hu : (p:ℝ) ≤ B^(1/4:ℝ)) :
      ∃ a : Probe (Index K) p, ∀ z ∈ T.image (coords K), a.red z ∈ a.A := by
    obtain ⟨v,hv,A,hA,ha⟩ := h p hp hl hu
    exact reduction_probe K v hv A hA T ha
  have he := integer_bound (Index K) L B hB (T.image (coords K)) hb hq
  have hi : Function.Injective (coords K) := (coordsEquiv K).injective
  rw [Finset.card_image_of_injective T hi,index_card,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [index_card]
  exact he

end Integral
end SelmerRank.CubicVariance
