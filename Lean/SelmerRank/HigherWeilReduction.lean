import SelmerRank.HigherWeilClasses
import SelmerRank.PfaffianWeilLocal
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Finite adelic reduction of arbitrary rank. We move transvections past
local diagonal factors and approximate their coefficients simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3800
noncomputable section
open Matrix NumberField Filter Set
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.HigherWeilReduction
open CubicWeilFinite PfaffianWeilLocal

variable {K F E : Type} [Field K] [NumberField K] [Field F] [Field E] {m : ℕ} {i j : Fin m}

def trans (hij : i ≠ j) (x : F) : GL (Fin m) F :=
  GeneralLinearGroup.mk'' (transvection i j x) (by simp [hij])

theorem trans_val (hij : i ≠ j) (x : F) : (trans hij x).val = transvection i j x := rfl

theorem trans_zero (hij : i ≠ j) : trans hij (0 : F) = 1 := by
  apply Units.ext
  simp [trans_val]

theorem trans_mul (hij : i ≠ j) (x y : F) : trans hij x * trans hij y = trans hij (x+y) :=
  Units.ext (transvection_mul_transvection_same i j hij x y)

theorem trans_inv (hij : i ≠ j) (x : F) : (trans hij x)⁻¹ = trans hij (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [trans_mul,add_neg_cancel,trans_zero])

theorem trans_map (φ : F →+* E) (hij : i ≠ j) (x : F) :
    GeneralLinearGroup.map φ (trans hij x) = trans hij (φ x) := by
  apply Units.ext
  ext a b
  simp [GeneralLinearGroup.map_apply,trans_val,transvection,single_apply,one_apply,apply_ite φ]

theorem trans_conj (hij : i ≠ j) (x : F) (t : Fin m → Fˣ) :
    (diag t)⁻¹ * trans hij x * diag t = trans hij ((t i).val⁻¹ * x * (t j).val) := by
  apply Units.ext
  ext a b
  simp only [Units.val_mul,diag_inv_val,diag_val,Matrix.mul_diagonal,Matrix.diagonal_mul,
    trans_val,transvection,Matrix.add_apply,single_apply,one_apply,Units.val_inv_eq_inv_val]
  split_ifs <;> simp_all

theorem trans_entry (hij : i ≠ j) (x : F) (g : GL (Fin m) F) (p q : Fin m) :
    (g * trans hij x * g⁻¹).val p q =
      (1 : Matrix (Fin m) (Fin m) F) p q + x * (g.val p i * (g⁻¹).val j q) := by
  rw [Units.val_mul,Units.val_mul,trans_val,transvection,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,Units.mul_inv,Matrix.add_apply]
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
    ring
  · exact fun a _ ha => by rw [Matrix.mul_single_apply_of_ne x i j p a ha g.val,zero_mul]
  · simp

theorem trans_mem (v : FinitePrime K) (hij : i ≠ j) (g : GL (Fin m) (LocalField v))
    (x : LocalField v) (h : ∀ p q, localValuation v (x * (g.val p i * (g⁻¹).val j q)) ≤ 1) :
    g * trans hij x * g⁻¹ ∈ ordinary v m := by
  rw [mem_ordinary]
  constructor
  · intro p q
    rw [trans_entry]
    apply le_trans ((localValuation v).map_add _ _)
    exact max_le (by simp [Matrix.one_apply]; split_ifs <;> simp) (h p q)
  · rw [Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,trans_val,
      det_transvection_of_ne _ _ hij,mul_one,←Matrix.det_mul,Units.mul_inv,Matrix.det_one,map_one]

theorem trans_precision (v : FinitePrime K) (hij : i ≠ j) (g : GL (Fin m) (LocalField v)) :
    ∃ t : (LocalField v)ˣ, (g ∈ ordinary v m → t = 1) ∧ ∀ x : LocalField v,
      localValuation v (x / t.val) ≤ 1 → g * trans hij x * g⁻¹ ∈ ordinary v m := by
  by_cases hg : g ∈ ordinary v m
  · refine ⟨1,fun _ => rfl,fun x hx => trans_mem v hij g x ?_⟩
    rw [Units.val_one,div_one] at hx
    obtain ⟨h₁,h₂⟩ := (localGL_iff_both v g).mp ((mem_ordinary v g).mp hg)
    intro p q
    rw [map_mul,map_mul]
    exact le_trans (mul_le_mul_of_nonneg_right hx (by simp)) (by
      rw [one_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (h₁ p i) (by simp)) (by rw [one_mul]; exact h₂ j q))
  let c : Option (Fin m × Fin m) → LocalField v
    | none => 1
    | some p => g.val p.1 i * (g⁻¹).val j p.2
  obtain ⟨a,ha⟩ := Finite.exists_max (fun p => localValuation v (c p))
  have hn : c a ≠ 0 := by
    have hm := ha none
    intro h
    rw [h,map_zero] at hm
    simp [c] at hm
  refine ⟨(Units.mk0 (c a) hn)⁻¹,fun h => (hg h).elim,fun x hx => trans_mem v hij g x ?_⟩
  rw [Units.val_inv_eq_inv_val,Units.val_mk0,div_inv_eq_mul,map_mul] at hx
  intro p q
  rw [map_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (ha (some (p,q))) (by simp)) hx

abbrev Family (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  ∀ v : FinitePrime K, GL (Fin m) (LocalField v)

def Restricted (g : Family K m) := ∀ᶠ v in cofinite, g v ∈ ordinary v m

def Approx (s : Family K m) := ∀ g : Family K m, Restricted g → ∃ γ : GL (Fin m) K, ∀ v,
  g v * s v * (GeneralLinearGroup.map (algebraMap K (LocalField v)) γ)⁻¹ * (g v)⁻¹ ∈ ordinary v m

theorem Approx.one : Approx (1 : Family K m) := by
  intro g _
  exact ⟨1,fun v => by simp⟩

theorem Approx.mul {s t : Family K m} (hs : Approx s) (ht : Approx t) (h : Restricted s) :
    Approx (s*t) := by
  intro g hg
  obtain ⟨a,ha⟩ := hs g hg
  obtain ⟨b,hb⟩ := ht (g*s) ((hg.and h).mono (fun v hv => (ordinary v m).mul_mem hv.1 hv.2))
  refine ⟨a*b,fun v => ?_⟩
  have H := (ordinary v m).mul_mem (hb v) (ha v)
  simp only [Pi.mul_apply,map_mul] at H ⊢
  convert H using 1
  group

theorem approx_trans (hij : i ≠ j) (x : ∀ v : FinitePrime K, LocalField v)
    (hx : ∀ᶠ v in cofinite, x v = 0) : Approx (fun v => trans hij (x v)) := by
  intro g hg
  choose t ht he using fun v => trans_precision v hij (g v)
  obtain ⟨a,ha⟩ := localUpper_approximation t x ((hg.and hx).mono fun v hv => ⟨ht v hv.1,hv.2⟩)
  refine ⟨trans hij a,fun v => ?_⟩
  rw [trans_map,trans_inv,mul_assoc (g v),trans_mul,←sub_eq_add_neg]
  exact he v _ (ha v)

theorem diag_pi_one : diag (1 : Fin m → Fˣ) = 1 := CubicWeilFinite.diag_one

def d (s : Data m K) : Family K m := fun v => diag (s v)

theorem d_one : d (1 : Data m K) = 1 := funext fun _ => diag_one

theorem d_mul (s t : Data m K) : d (s*t) = d s * d t := by
  funext v
  apply Units.ext
  simp only [Pi.mul_apply,d,diag_val,Units.val_mul,Matrix.diagonal_mul_diagonal]

def Core (s : Family K m) :=
  (∀ᶠ v in cofinite, s v = 1) ∧ ∀ t : Data m K, Approx ((d t)⁻¹ * s * d t)

theorem Core.one : Core (1 : Family K m) :=
  ⟨Eventually.of_forall fun _ => rfl,fun _ => by simpa using (Approx.one (K:=K) (m:=m))⟩

theorem Core.transvection (hij : i ≠ j) (x : ∀ v : FinitePrime K, LocalField v)
    (hx : ∀ᶠ v in cofinite, x v = 0) : Core (fun v => trans hij (x v)) := by
  refine ⟨hx.mono fun v hv => by simp only [hv,trans_zero],fun t => ?_⟩
  have he : (d t)⁻¹ * (fun v => trans hij (x v)) * d t =
      fun v => trans hij ((t v i).val⁻¹ * x v * (t v j).val) :=
    funext fun v => trans_conj hij (x v) (t v)
  rw [he]
  exact approx_trans hij _ (hx.mono fun v hv => by simp only [hv,mul_zero,zero_mul])

theorem Core.mul {s t : Family K m} (hs : Core s) (ht : Core t) : Core (s*t) := by
  refine ⟨(hs.1.and ht.1).mono fun v hv => by simp only [Pi.mul_apply,hv.1,hv.2,mul_one],fun a => ?_⟩
  rw [show (d a)⁻¹ * (s*t) * d a = ((d a)⁻¹ * s * d a) * ((d a)⁻¹ * t * d a) by group]
  exact (hs.2 a).mul (ht.2 a) (hs.1.mono fun v hv => by simp [hv])

theorem Core.conj {s : Family K m} (hs : Core s) (a : Data m K) :
    Core ((d a)⁻¹ * s * d a) := by
  refine ⟨hs.1.mono fun v hv => by simp [hv],fun t => ?_⟩
  simpa only [d_mul,_root_.mul_inv_rev,mul_assoc] using hs.2 (a*t)

def Reduced (g : Family K m) :=
  ∃ t : Data m K, (∀ᶠ v in cofinite, t v = 1) ∧ ∃ s : Family K m, Core s ∧ g = d t * s

theorem Reduced.core {s : Family K m} (hs : Core s) : Reduced s :=
  ⟨1,Eventually.of_forall (fun _ => rfl),s,hs,by rw [d_one,one_mul]⟩

theorem Reduced.one : Reduced (1 : Family K m) := Reduced.core Core.one

theorem Reduced.mul {s t : Family K m} (hs : Reduced s) (ht : Reduced t) : Reduced (s*t) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hs
  obtain ⟨x,hx,y,hy,rfl⟩ := ht
  refine ⟨a*x,(ha.and hx).mono fun v hv => by simp [hv.1,hv.2],_,(hb.conj x).mul hy,?_⟩
  rw [d_mul]
  group

def single (v : FinitePrime K) (g : GL (Fin m) (LocalField v)) : Family K m :=
  Pi.mulSingle v g

theorem single_mul (v : FinitePrime K) (g h : GL (Fin m) (LocalField v)) :
    single v (g*h) = single v g * single v h := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [single]
  · simp [single,hw]

theorem single_diag (v : FinitePrime K) (a : Fin m → (LocalField v)ˣ) :
    Reduced (single v (diag a)) := by
  let t : Data m K := Pi.mulSingle v a
  have ht : ∀ᶠ w in cofinite, t w = 1 := (eventually_cofinite_ne v).mono fun _ hw =>
    by simp [t,hw]
  refine ⟨t,ht,1,Core.one,?_⟩
  rw [mul_one]
  funext w
  by_cases hw : w = v
  · subst w
    simp [single,d,t]
  · simp [single,d,t,hw,diag_pi_one]

theorem single_trans (v : FinitePrime K) (hij : i ≠ j) (x : LocalField v) :
    Reduced (single v (trans hij x)) := by
  let y : ∀ w : FinitePrime K, LocalField w := Pi.single v x
  have hy : ∀ᶠ w in cofinite, y w = 0 := (eventually_cofinite_ne v).mono fun _ hw =>
    Pi.single_eq_of_ne hw x
  refine Reduced.core ?_
  have he : single v (trans hij x) = fun w => trans hij (y w) := by
    funext w
    by_cases hw : w = v
    · subst w
      simp [single,y]
    · simp [single,y,hw,trans_zero]
  rw [he]
  exact Core.transvection hij y hy

theorem single_reduced (v : FinitePrime K) (g : GL (Fin m) (LocalField v)) :
    Reduced (single v g) := by
  let P (A : Matrix (Fin m) (Fin m) (LocalField v)) :=
    ∃ h : GL (Fin m) (LocalField v), h.val = A ∧ Reduced (single v h)
  have h : P g.val := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
    · intro a ha
      rw [Matrix.det_diagonal,Finset.prod_ne_zero_iff] at ha
      let t (i : Fin m) := Units.mk0 (a i) (ha i (Finset.mem_univ _))
      exact ⟨diag t,rfl,single_diag v t⟩
    · intro t
      exact ⟨trans t.hij t.c,rfl,single_trans v t.hij t.c⟩
    · rintro A B _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
      exact ⟨a*b,rfl,(single_mul v a b).symm ▸ ha.mul hb⟩
  obtain ⟨a,ha,h⟩ := h
  exact (Units.ext ha : a = g) ▸ h

theorem reduced (x : Family K m) (hx : ∀ᶠ v in cofinite, x v = 1) : Reduced x := by
  suffices ∀ S : Finset (FinitePrime K), ∀ g : Family K m, (∀ v, v ∉ S → g v = 1) →
      Reduced g by
    exact this (eventually_cofinite.mp hx).toFinset x (fun v hv => by simpa using hv)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    rw [show g = 1 from funext fun v => hg v (by simp)]
    exact Reduced.one
  | @insert v S _ ih =>
    intro g hg
    let f := (single v (g v))⁻¹ * g
    have h : Reduced f := by
      apply ih
      intro w hw
      by_cases h : w = v
      · subst w
        simp [f,single]
      · simp [f,single,h,hg w (by simp [h,hw])]
    simpa only [f,mul_inv_cancel_left] using (single_reduced v (g v)).mul h

theorem finite_diagonal (g : Family K m) (hg : Restricted g) :
    ∃ t : Data m K, (∀ᶠ v in cofinite, t v = 1) ∧ ∃ γ : GL (Fin m) K,
      ∀ v, g v * GeneralLinearGroup.map (algebraMap K (LocalField v)) γ * (diag (t v))⁻¹ ∈
        ordinary v m := by
  let x : Family K m := fun v => if g v ∈ ordinary v m then 1 else g v
  have hx : ∀ᶠ v in cofinite, x v = 1 := hg.mono fun v hv => ite_eq_left hv
  have h₀ (v) : g v * (x v)⁻¹ ∈ ordinary v m := by
    unfold x
    split <;> simp_all only [inv_one,mul_one,mul_inv_cancel,Subgroup.one_mem]
  obtain ⟨t,ht,s,hs,h⟩ := reduced x hx
  have h₁ : Approx s := by simpa only [d_one,inv_one,one_mul,mul_one] using hs.2 1
  obtain ⟨γ,hγ⟩ := h₁ (d t) (ht.mono fun v hv => by simp [d,hv,diag_pi_one])
  refine ⟨t,ht,γ⁻¹,fun v => ?_⟩
  have hp := (ordinary v m).mul_mem (h₀ v) (hγ v)
  rw [map_inv]
  rw [h,Pi.mul_apply,←mul_assoc,←mul_assoc,mul_assoc (g v),
    inv_mul_cancel,mul_one] at hp
  exact hp

end SelmerRank.HigherWeilReduction
