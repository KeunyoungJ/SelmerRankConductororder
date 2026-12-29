import SelmerRank.HigherPotentialTwoModel

/-! The unit root of the normalized flex polynomial at residue characteristic two. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

open MvPolynomial in
theorem potential_two_root (hv : residueCharacteristic v = 2) (t : F) (ht : w t < 1) :
    ∃ q : A, IsUnit q ∧ 3*(q:F)^4+(q:F)^3-216*t*(q:F)^2-12*t*(q:F)-t-1296*t^2 = 0 := by
  let f := (LocalIntegers v).subtype
  obtain ⟨b,hb⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (r:=t) ht.le
  change f b = t at hb
  have h₂ : (2:k) = 0 := (CharP.cast_eq_zero_iff k (residueCharacteristic v) 2).mpr (by rw [hv])
  have h₀ : φ b = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff (v:=w)).mpr (by change w (f b) < 1; rw [hb]; exact ht))
  have h₃ : φ (3:A) = (3:k) := map_ofNat _ _
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    C (3:A)*X 0^4 + X 0^3 - C (216*b)*X 0^2 - C (12*b)*X 0 - C b - C (1296*b^2)
  have he (i : Fin 1) : 0 - eval (fun _ => 1) (p i) ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,h₀,h₃]
    linear_combination -2*h₂
  obtain ⟨z,hz,hz'⟩ := regularPolynomial_local_lift v p (fun _ => 1) (fun _ => 0) he (by
    rw [Matrix.det_fin_one]
    simp [p,h₀,h₃]
    intro h
    exact (one_ne_zero : (1:k) ≠ 0) (by linear_combination h - 7*h₂))
  refine ⟨z 0,?_,?_⟩
  · have h := hz 0
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at h
    rw [←IsLocalRing.residue_ne_zero_iff_isUnit]
    exact h.trans_ne one_ne_zero
  · have h := congrArg f (hz' 0)
    simp only [p,eval_C,eval_X,map_sub,map_add,map_mul,map_pow,map_zero,map_ofNat,hb] at h
    exact h


theorem potential_two_quartic (d t q : F)
    (hq : 3*q^4+q^3-216*t*q^2-12*t*q-t-1296*t^2 = 0) :
    let V : WeierstrassCurve F := ⟨0,d/4,0,-36*d^2*t,-d^3*t⟩
    V.Ψ₃.eval (d*q) = 0 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  dsimp only
  simp only [Ψ₃,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_ofNat,b₂,b₄,b₆,b₈]
  linear_combination d^4*hq

theorem potential_two_value (d t q y : F) (hd : d ≠ 0) (hq : q ≠ 0)
    (h : y^2 = (d*q)^3 + d/4*(d*q)^2 - 36*d^2*t*(d*q) - d^3*t) :
    (2*y/(d*q))^2 = d*(1+4*(q-36*t/q-t/q^2)) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [div_pow,mul_pow,h]
  field_simp
  ring


theorem potential_two_flex (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (C : VariableChange F) (a : localDivisionField v W)
    (ha : ((C • W)⁄(localDivisionField v W)).Ψ₃.eval a = 0) :
    ∃ y, ∃ h : ((C • W)⁄(localDivisionField v W)).toAffine.Nonsingular a y,
      3 • Affine.Point.some a y h = 0 := by
  let L := localDivisionField v W
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : DecidableEq L := swanDecidable v L
  obtain ⟨p,hp,he⟩ := swan_flex_frame v W hv hW C
  have hc (i : Fin 4) : ∃ (x y : L) (h : ((C • W)⁄L).toAffine.Nonsingular x y),
      p i = Affine.Point.some x y h := by
    cases hi : p i with
    | zero => exact ((hp i).1 hi).elim
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose x y h hh using hc
  have hi : Function.Injective x := by
    intro i j hij
    by_contra hn
    obtain ⟨h₁,h₂⟩ := he i j hn
    exact swan_flex_x_distinct ((C • W)⁄L) _ _ _ _ (h i) (h j)
      (fun e => h₁ ((hh i).trans (e.trans (hh j).symm)))
      (fun e => h₂ ((hh i).trans (e.trans (congrArg Neg.neg (hh j).symm)))) hij
  have hr (i : Fin 4) : ((C • W)⁄L).Ψ₃.eval (x i) = 0 := by
    have h₃ := (hp i).2
    rw [hh] at h₃
    exact (swan_flex_point _ _ _ (h i) h₃).1
  have h₃ : (3:L) ≠ 0 := by norm_num
  rw [swan_quartic_factor _ h₃ x hi hr] at ha
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
    mul_eq_zero,sub_eq_zero,h₃,false_or] at ha
  have h₀ : ∃ i, a = x i := by
    rcases ha with ((h'|h')|h')|h'
    · exact ⟨0,h'⟩
    · exact ⟨1,h'⟩
    · exact ⟨2,h'⟩
    · exact ⟨3,h'⟩
  obtain ⟨i,rfl⟩ := h₀
  have h₄ := (hp i).2
  rw [hh] at h₄
  refine ⟨y i,h i,?_⟩
  convert h₄ using 1
  congr 9
  all_goals exact Subsingleton.elim _ _

end SelmerRank.HigherRecord
