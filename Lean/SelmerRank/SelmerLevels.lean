import SelmerRank.SelmerGroup
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m n : ℕ}

def cocycleRaise (h : m ∣ n) (a : TorsionCocycle W m) : TorsionCocycle W n :=
  ⟨a.val,a.locallyConstant,fun σ => by
    obtain ⟨k,rfl⟩ := h
    rw [mul_nsmul,a.torsion]
    simp,a.cocycle⟩

theorem cocycleRaise_rel (h : m ∣ n) {a b : TorsionCocycle W m}
    (hab : (torsionCocycleSetoid W m).r a b) :
    (torsionCocycleSetoid W n).r (cocycleRaise h a) (cocycleRaise h b) := by
  obtain ⟨P,hP,hc⟩ := hab
  refine ⟨P,?_,hc⟩
  obtain ⟨k,rfl⟩ := h
  rw [mul_nsmul,hP]
  simp

def levelRaise (h : m ∣ n) : TorsionH1 W m →+ TorsionH1 W n where
  toFun := Quotient.map (cocycleRaise h) (fun _ _ => cocycleRaise_rel h)
  map_zero' := rfl
  map_add' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => rfl

theorem localImage_raise {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : m ∣ n) (a : TorsionH1 W m) :
    localKummerImage W i (levelRaise h a) ↔ localKummerImage W i a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change LocalKummerCondition W i (cocycleRaise h a) ↔ LocalKummerCondition W i a
    rw [localKummerCondition_iff_coboundary,localKummerCondition_iff_coboundary]
    rfl

variable [NumberField K]

def selmerRaise (h : m ∣ n) : SelmerClasses W m →+ SelmerClasses W n where
  toFun a := ⟨levelRaise h a.val,⟨fun v => by
    let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact (localImage_raise (finitePlaceEmbedding v) h a.val).mpr (a.property.1 v),fun v => by
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact (localImage_raise (infinitePlaceEmbedding v) h a.val).mpr (a.property.2 v)⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

def NoRationalTwoTorsion (W : WeierstrassCurve K) : Prop :=
  ∀ P : W.toAffine.Point, 2 • P = 0 → P = 0

theorem noTwoTorsion_fixed (h : NoRationalTwoTorsion W) (Q : GeometricPoints W)
    (hQ : 2 • Q = 0) (hfix : ∀ σ, galoisPointMap W σ Q = Q) : Q = 0 := by
  obtain ⟨P,rfl⟩ := (rationalPointMap_range_iff_fixed W Q).mpr hfix
  have he : 2 • P = 0 := (rationalPointMap_injective W) (by rw [map_nsmul,hQ,map_zero])
  rw [h P he,map_zero]

theorem twoTorsion_coboundary (h : NoRationalTwoTorsion W) (Q : GeometricPoints W)
    (hQ : 4 • Q = 0) (hc : ∀ σ, 2 • coboundary W Q σ = 0) : 2 • Q = 0 := by
  apply noTwoTorsion_fixed h
  · rw [← mul_nsmul]
    exact hQ
  · intro σ
    apply sub_eq_zero.mp
    rw [map_nsmul,← nsmul_sub]
    exact hc σ

theorem levelRaise_two_four_injective (h : NoRationalTwoTorsion W) :
    Function.Injective (levelRaise (W:=W) (show 2 ∣ 4 by decide)) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      intro he
      have he' : Quotient.mk (torsionCocycleSetoid W 4) (cocycleRaise (show 2 ∣ 4 by decide) a) =
          Quotient.mk _ (cocycleRaise (show 2 ∣ 4 by decide) b) := he
      obtain ⟨Q,hQ,hc⟩ := Quotient.exact he'
      change ∀ σ, a.val σ = b.val σ + coboundary W Q σ at hc
      apply Quotient.sound
      refine ⟨Q,twoTorsion_coboundary h Q hQ (fun σ => ?_),hc⟩
      have hh := congrArg (2 • ·) (hc σ)
      simpa [nsmul_add,a.torsion,b.torsion] using hh.symm

theorem selmerRaise_two_four_injective (h : NoRationalTwoTorsion W) :
    Function.Injective (selmerRaise (W:=W) (show 2 ∣ 4 by decide)) :=
  fun _ _ hAB => Subtype.ext (levelRaise_two_four_injective h (congrArg Subtype.val hAB))

/-- Every class killed by two at level four comes from level two. -/
theorem levelRaise_two_four_range (h : NoRationalTwoTorsion W)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, 2 • P = Q) (a : TorsionH1 W 4)
    (ha : 2 • a = 0) : ∃ b, levelRaise (show 2 ∣ 4 by decide) b = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change 2 • cocycleClass a = 0 at ha
    rw [← cocycleClass_nsmul,cocycleClass_eq_zero] at ha
    obtain ⟨Q,hQ,hc⟩ := ha
    have h2Q := twoTorsion_coboundary h Q hQ (fun σ => by
      rw [← hc σ,cocycle_val_nsmul,← mul_nsmul]
      exact a.torsion σ)
    obtain ⟨P,hP⟩ := hdiv Q
    have h4P : 4 • P = 0 := by rw [show (4:ℕ)=2*2 by decide,mul_nsmul,hP,h2Q]
    let b : TorsionCocycle W 2 :=
      ⟨fun σ => a.val σ - coboundary W P σ,
        (a.locallyConstant.prodMk ((galoisPointMap_locallyConstant W P).comp (·-P))).comp (fun p => p.1-p.2),
        fun σ => by
          rw [nsmul_sub,← cocycle_val_nsmul,hc σ]
          unfold coboundary
          rw [nsmul_sub,← map_nsmul,hP,sub_self],
        fun σ τ => by simp only [a.cocycle,coboundary,galoisPointMap_mul,map_sub]; abel⟩
    refine ⟨cocycleClass b,?_⟩
    symm
    apply Quotient.sound
    refine ⟨P,h4P,fun σ => ?_⟩
    change a.val σ = a.val σ - coboundary W P σ + coboundary W P σ
    abel

theorem selmerRaise_two_four_range (h : NoRationalTwoTorsion W)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, 2 • P = Q) (a : SelmerClasses W 4)
    (ha : 2 • a = 0) : ∃ b, selmerRaise (show 2 ∣ 4 by decide) b = a := by
  obtain ⟨b,hb⟩ := levelRaise_two_four_range h hdiv a.val (congrArg Subtype.val ha)
  have hloc : (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) b) ∧
      (∀ v : NumberField.InfinitePlace K, localKummerImage W (infinitePlaceEmbedding v) b) := by
    constructor
    · intro v
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact (localImage_raise (finitePlaceEmbedding v) (show 2 ∣ 4 by decide) b).mp (hb ▸ a.property.1 v)
    · intro v
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact (localImage_raise (infinitePlaceEmbedding v) (show 2 ∣ 4 by decide) b).mp (hb ▸ a.property.2 v)
  exact ⟨⟨b,hloc⟩,Subtype.ext hb⟩

def selmerTwoKernelEquiv (h : NoRationalTwoTorsion W)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, 2 • P = Q) :
    SelmerClasses W 2 ≃ {a : SelmerClasses W 4 // 2 • a = 0} :=
  Equiv.ofBijective (fun a => ⟨selmerRaise (show 2 ∣ 4 by decide) a,by
      rw [← map_nsmul,selmer_level_kills,map_zero]⟩)
    ⟨fun _ _ he => selmerRaise_two_four_injective h (congrArg Subtype.val he),
      fun a => by obtain ⟨b,hb⟩ := selmerRaise_two_four_range h hdiv a.val a.property
                  exact ⟨b,Subtype.ext hb⟩⟩

def exactOrderCount (W : WeierstrassCurve K) (m : ℕ) : ℕ :=
  Nat.card {a : SelmerClasses W m // addOrderOf a = m}

theorem exactOrderCount_prime (p : ℕ) (hp : p.Prime) [Finite (SelmerClasses W p)] :
    exactOrderCount W p + 1 = Nat.card (SelmerClasses W p) := by
  have h (a : SelmerClasses W p) : addOrderOf a = p ↔ a ≠ 0 := by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills a)
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · have hz : a = 0 := by
        have hd' : addOrderOf a ∣ 1 := by rw [h]
        simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd')
      simp [hz,hp.ne_one.symm]
    · exact ⟨fun _ h0 => hp.ne_one (by simpa [h0] using h.symm),fun _ => h⟩
  let e := Equiv.sumCompl (fun a : SelmerClasses W p => addOrderOf a = p)
  have hc := Nat.card_congr e
  rw [Nat.card_sum] at hc
  have hz : Nat.card {a : SelmerClasses W p // ¬ addOrderOf a = p} = 1 := by
    let e' : {a : SelmerClasses W p // ¬ addOrderOf a = p} ≃ Unit :=
      ⟨fun _ => (),fun _ => ⟨0,by simp [hp.ne_one.symm]⟩,
        fun a => Subtype.ext (by simpa [h,eq_comm] using a.property),fun _ => rfl⟩
    simpa using Nat.card_congr e'
  rw [hz] at hc
  exact hc

theorem exactOrderCount_four [Finite (SelmerClasses W 4)] (h : NoRationalTwoTorsion W)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, 2 • P = Q) :
    exactOrderCount W 4 + Nat.card (SelmerClasses W 2) = Nat.card (SelmerClasses W 4) := by
  have hh (a : SelmerClasses W 4) : addOrderOf a = 4 ↔ ¬ 2 • a = 0 := by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills a)
    have hcases : addOrderOf a = 1 ∨ addOrderOf a = 2 ∨ addOrderOf a = 4 := by
      have hpos : 0 < addOrderOf a := Nat.pos_of_dvd_of_pos hd (by decide)
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
      interval_cases h : addOrderOf a <;> norm_num [h] at *
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
    rcases hcases with h|h|h <;> simp [h]
  let e := Equiv.sumCompl (fun a : SelmerClasses W 4 => addOrderOf a = 4)
  have hc := Nat.card_congr e
  rw [Nat.card_sum] at hc
  have hz : Nat.card {a : SelmerClasses W 4 // ¬ addOrderOf a = 4} =
      Nat.card (SelmerClasses W 2) := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight (fun a => ?_))).trans
      (Nat.card_congr (selmerTwoKernelEquiv h hdiv)).symm
    simp [hh]
  rw [hz] at hc
  exact hc

end SelmerRank
