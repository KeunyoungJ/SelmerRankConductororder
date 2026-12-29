import SelmerRank.KummerTransition

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {G : Type} [AddCommGroup G] (p : ℕ)

theorem finite_group_power_divisible [Finite G] (x : G) (a : ℕ) :
    ∃ b : ℕ, ∃ y : G, p^b • x = p^(a+b) • y := by
  have hn := not_injective_infinite_finite (fun b : ℕ => p^b • x)
  simp only [Function.Injective,not_forall] at hn
  obtain ⟨i,j,he,hne⟩ := hn
  have hh : ∃ i j : ℕ, i<j ∧ p^i • x = p^j • x := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := hh
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hstep : ∀ n : ℕ, p^i • x = p^(i+n*d) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = p^(i+n*d) • x := ih
        _ = p^(n*d) • (p^i • x) := by rw [← mul_nsmul,← pow_add]
        _ = p^(n*d) • (p^j • x) := by rw [he]
        _ = _ := by
          rw [← mul_nsmul,← pow_add,show j+n*d=i+(n+1)*d by
            have hdi : i+d=j := by dsimp [d]; omega
            rw [Nat.succ_mul]
            omega]
  have hle : a ≤ a*d := by nlinarith
  refine ⟨i,p^(a*d-a) • x,?_⟩
  rw [← mul_nsmul,← pow_add,show a*d-a+(a+i)=i+a*d by omega]
  exact hstep a

variable [Fact p.Prime] {r : ℕ}

def rationalDivisionCoordinate (π : G →+ (Fin r → ℤ)) (a : ℕ) :
    G →+ (Fin r → PadicDivisible p) where
  toFun x j := π x j • padicGenerator p a
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [map_add,add_zsmul]

theorem rationalDivisionCoordinate_kills (π : G →+ (Fin r → ℤ)) (a : ℕ) (x : G) :
    rationalDivisionCoordinate p π a (p^a • x) = 0 := by
  funext j
  change π (p^a • x) j • padicGenerator p a = 0
  rw [map_nsmul]
  change ((p^a:ℕ) • π x j) • padicGenerator p a = 0
  rw [nsmul_eq_mul,← addOrderOf_dvd_iff_zsmul_eq_zero,padicGenerator_order]
  exact dvd_mul_right _ _

def divisionToPadic (π : G →+ (Fin r → ℤ)) (a : ℕ) :
    DivisionQuotient G (p^a) →+ (Fin r → PadicDivisible p) :=
  QuotientAddGroup.lift _ (rationalDivisionCoordinate p π a) (by
    rintro _ ⟨x,rfl⟩
    exact rationalDivisionCoordinate_kills p π a x)

theorem divisionToPadic_mk (π : G →+ (Fin r → ℤ)) (a : ℕ) (x : G) (j : Fin r) :
    divisionToPadic p π a (QuotientAddGroup.mk x) j = π x j • padicGenerator p a := rfl

theorem divisionToPadic_compatible (π : G →+ (Fin r → ℤ)) (i j : ℕ) (h : i ≤ j)
    (x : DivisionQuotient G (p^i)) :
    divisionToPadic p π j (divisionPowMap p i j h x) = divisionToPadic p π i x := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    rw [divisionPowMap_mk]
    funext k
    rw [divisionToPadic_mk,divisionToPadic_mk,map_nsmul]
    change ((p^(j-i):ℕ) • π x k) • padicGenerator p j = _
    rw [nsmul_eq_mul,mul_comm,mul_zsmul,natCast_zsmul]
    have hh := padicGenerator_down p i (j-i)
    rw [show i+(j-i)=j by omega] at hh
    rw [hh]

def divisionLimitToPadic (π : G →+ (Fin r → ℤ)) :
    DivisionLimit G p →ₗ[ℤ] (Fin r → PadicDivisible p) :=
  DirectLimit.Module.lift ℤ ℕ _ (divisionPowMap p)
    (fun i => (divisionToPadic p π i).toIntLinearMap) (divisionToPadic_compatible p π)

theorem divisionLimitToPadic_of (π : G →+ (Fin r → ℤ)) (a : ℕ)
    (x : DivisionQuotient G (p^a)) :
    divisionLimitToPadic p π (divisionLimitOf p a x) = divisionToPadic p π a x := rfl

theorem divisionLimitToPadic_surjective (π : G →+ (Fin r → ℤ)) (hπ : Function.Surjective π) :
    Function.Surjective (divisionLimitToPadic p π) := by
  intro y
  choose a n h using fun j : Fin r => padicDivisible_repr p (y j)
  let A := ∑ j : Fin r, a j
  have ha (j : Fin r) : a j ≤ A := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let b : Fin r → ℤ := fun j => (p^(A-a j)*n j:ℕ)
  obtain ⟨x,hx⟩ := hπ b
  refine ⟨divisionLimitOf p A (QuotientAddGroup.mk x),?_⟩
  rw [divisionLimitToPadic_of]
  funext j
  rw [divisionToPadic_mk,hx]
  change ((p^(A-a j)*n j:ℕ):ℤ) • padicGenerator p A = y j
  rw [natCast_zsmul,mul_nsmul]
  have hh := padicGenerator_down p (a j) (A-a j)
  rw [show a j+(A-a j)=A by have := ha j; omega] at hh
  rw [hh]
  exact h j

theorem divisionLimitToPadic_ker_zero (π : G →+ (Fin r → ℤ)) (hπ : Function.Surjective π)
    [Finite π.ker] (a : ℕ) (x : G)
    (hx : divisionToPadic p π a (QuotientAddGroup.mk x) = 0) :
    divisionLimitOf p a (QuotientAddGroup.mk x) = 0 := by
  have hdiv (j : Fin r) : (p^a:ℤ) ∣ π x j := by
    have hh := congrFun hx j
    rw [divisionToPadic_mk,Pi.zero_apply] at hh
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero,padicGenerator_order] at hh
    exact hh
  choose q hq using hdiv
  obtain ⟨z,hz⟩ := hπ q
  have ht : x-(p^a) • z ∈ π.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_nsmul,hz,sub_eq_zero]
    funext j
    exact hq j
  let t : π.ker := ⟨x-p^a • z,ht⟩
  obtain ⟨b,w,hw⟩ := finite_group_power_divisible p t a
  have he : p^b • x = p^(a+b) • (w.val+z) := by
    have hh := congrArg (fun t : π.ker => t.val) hw
    change p^b • (x-p^a • z) = p^(a+b) • w.val at hh
    rw [nsmul_sub,← mul_nsmul,← pow_add] at hh
    rw [nsmul_add]
    exact sub_eq_iff_eq_add.mp hh
  have h0 : divisionPowMap p a (a+b) (by omega) (QuotientAddGroup.mk x) = 0 := by
    rw [divisionPowMap_mk,show a+b-a=b by omega,QuotientAddGroup.eq_zero_iff]
    exact ⟨_,he.symm⟩
  rw [← divisionLimitOf_map p a (a+b) (by omega),h0,map_zero]

theorem divisionLimitToPadic_injective (π : G →+ (Fin r → ℤ)) (hπ : Function.Surjective π)
    [Finite π.ker] : Function.Injective (divisionLimitToPadic p π) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  induction x using DirectLimit.induction with
  | _ a x =>
    induction x using QuotientAddGroup.induction_on with
    | _ z =>
      change divisionLimitToPadic p π (divisionLimitOf p a (QuotientAddGroup.mk z)) = 0 at hx
      rw [divisionLimitToPadic_of] at hx
      exact divisionLimitToPadic_ker_zero p π hπ a z hx

end SelmerRank
