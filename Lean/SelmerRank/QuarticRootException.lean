import SelmerRank.QuarticUniversalPolynomial
import SelmerRank.QuarticLatticeDenominators
import SelmerRank.QuarticArchResidueDiscrepancy

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField Set Polynomial
open scoped Classical NumberField

namespace SelmerRank

theorem BinaryQuartic.leading_zero_or_not_irreducible_of_projectiveRoot
    {K : Type} [Field K] (f : BinaryQuartic K) (h : f.projectiveRoots.Nonempty) :
    f.a₀ = 0 ∨ ¬ Irreducible f.affinePolynomial := by
  obtain ⟨p,hp⟩ := h
  rcases projectivePoint_eq_infinity_or_affine p with h | ⟨x,h⟩
  · exact Or.inl ((f.mem_projectiveRoots_infinity).1 (h ▸ hp))
  by_cases h₀ : f.a₀=0
  · exact Or.inl h₀
  right
  have hc : f.affinePolynomial.coeff 4=f.a₀ := by
    simp [BinaryQuartic.affinePolynomial, coeff_add, coeff_C_mul, coeff_X_pow]
  have hdeg : 4≤f.affinePolynomial.natDegree := le_natDegree_of_ne_zero (hc ▸ h₀)
  have hr : f.affinePolynomial.IsRoot x := by
    rw [Polynomial.IsRoot, f.affinePolynomial_eval]
    exact (f.mem_projectiveRoots_affine x).1 (h ▸ hp)
  exact fun hi=>hi.not_isRoot_of_natDegree_ne_one (by omega) hr

variable {K : Type} [Field K] [NumberField K]

def quarticSpecializationExceptions (K : Type) [Field K] [NumberField K] (B : ℝ) :
    Set (Fin 5 → 𝓞 K) :=
  {x | (∀ i, ‖integerArchEmbedding K (x i)‖≤B) ∧
    (x 0=0 ∨ ¬ Irreducible ((quarticUniversalPolynomial K).map
      (MvPolynomial.eval (fun i=>(x i:K)))))}

/-- Specialization of Cohen, Proc. London Math. Soc. (3) 43 (1981),
Theorem 2.5(ii), p. 231, to the universal quartic and the excluded
leading coefficient. The theorem's fixed integral basis height is the
degree-th power of the coefficient norm; equivalence of norms replaces
the basis box by a mixed archimedean box. -/
def CohenQuarticSpecializationInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Irreducible (quarticUniversalPolynomial (𝓞 K)) →
    ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 2≤B →
      (Nat.card (quarticSpecializationExceptions K B) : ℝ) ≤
        C * B^((9 : ℝ)/2 * Module.finrank ℚ K) * Real.log B

theorem quarticSpecializationExceptions_finite (B : ℝ) (hB : 0≤B) :
    (quarticSpecializationExceptions K B).Finite := by
  let S := quarticSpecializationExceptions K B
  let T := integralArchBox (K:=K) B
  let : Finite T := (integralArchBox_finite B hB).to_subtype
  let enc (x : S) (_i : Fin 5) : T := ⟨x.val _i,x.property.1 _i⟩
  have hi : Function.Injective enc := fun _ _ h=>Subtype.ext (funext fun i=>
    congrArg Subtype.val (congrFun h i))
  let : Finite S := Finite.of_injective enc hi
  exact Set.toFinite S

def quarticRootExceptionBox (q : QuarticAdelicClass K) (B : ℝ) : Set (BinaryQuartic K) :=
  {f | f∈quarticCoefficientBox q B ∧ f.projectiveRoots.Nonempty}

theorem quarticRootExceptionBox_card (hCohen : CohenQuarticSpecializationInput)
    (q : QuarticAdelicClass K) :
    ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 2≤B →
      (quarticRootExceptionBox q B).Finite ∧
        (Nat.card (quarticRootExceptionBox q B) : ℝ) ≤
          C * B^((55 : ℝ)/12 * Module.finrank ℚ K) := by
  obtain ⟨C,hC,h⟩ := hCohen K (quarticUniversalPolynomial_irreducible (𝓞 K))
  obtain ⟨D,d,hD,hd,hclear⟩ := quarticCoefficientBox_clear_denominators q
  let n : ℝ := Module.finrank ℚ K
  let e := (55 : ℝ)/12*n
  let ε := n/12
  have hn : 0<n := by
    dsimp [n]
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hD₀ : 0≤D := by linarith
  refine ⟨C / ε * D^e, by positivity, ?_⟩
  intro B hB
  have hB₀ : 0≤B := by linarith
  have hDB : 2≤D*B := hB.trans (le_mul_of_one_le_left hB₀ hD)
  have hDB₀ : 0≤D*B := by positivity
  let S := quarticRootExceptionBox q B
  let T := quarticSpecializationExceptions K (D*B)
  choose x hnorm hx using fun f : S => hclear B hB₀ f.val f.property.1
  have hroot (f : S) : (BinaryQuartic.ofCoeffs (fun i=>(x f i:K))).projectiveRoots.Nonempty := by
    rw [hx f, BinaryQuartic.projectiveRoots_scaleCoeffs _ _ hd]
    exact f.property.2
  let enc (f : S) : T := ⟨x f, hnorm f, by
    rw [quarticUniversalPolynomial_specialize]
    rcases (BinaryQuartic.leading_zero_or_not_irreducible_of_projectiveRoot _ (hroot f)) with h₀|h₀
    · exact Or.inl (RingOfIntegers.coe_injective h₀)
    · exact Or.inr h₀⟩
  have hi : Function.Injective enc := by
    intro f g he
    have hxfg : x f=x g := congrArg Subtype.val he
    have hfg : f.val.scaleCoeffs d=g.val.scaleCoeffs d := by rw [←hx f,←hx g,hxfg]
    apply Subtype.ext
    rw [← BinaryQuartic.ofCoeffs_coeffs f.val,← BinaryQuartic.ofCoeffs_coeffs g.val]
    congr 1
    funext i
    have hco := congrFun (congrArg BinaryQuartic.coeffs hfg) i
    simpa only [BinaryQuartic.scaleCoeffs_coeffs,mul_right_inj' hd] using hco
  let : Finite T := (quarticSpecializationExceptions_finite _ hDB₀).to_subtype
  let : Finite S := Finite.of_injective enc hi
  refine ⟨Set.toFinite S, ?_⟩
  have hcard : (Nat.card S : ℝ) ≤ (Nat.card T : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective enc hi
  calc
    _ ≤ C*(D*B)^((9 : ℝ)/2*n)*Real.log (D*B) := hcard.trans (h _ hDB)
    _ ≤ C*(D*B)^((9 : ℝ)/2*n)*((D*B)^ε/ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hDB₀ hε) (by positivity)
    _ = (C/ε*D^e)*B^e := by
      have he : e=(9 : ℝ)/2*n+ε := by dsimp [e,ε]; ring
      calc
        _ = C/ε*((D*B)^((9 : ℝ)/2*n)*(D*B)^ε) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by linarith : 0<D*B), ← he, Real.mul_rpow hD₀ hB₀]
          ring

theorem quarticRootExceptionBox_shell (hCohen : CohenQuarticSpecializationInput)
    (q : QuarticAdelicClass K) (R ρ : ℝ) (hR : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ C : ℝ, 0≤C ∧ ∀ Z : ℝ, 1≤Z →
      (quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))).Finite ∧
      (Nat.card (quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))) : ℝ) ≤
        C * Z^(5/6-1/48 : ℝ) := by
  obtain ⟨C,hC,h⟩ := quarticRootExceptionBox_card hCohen q
  let n : ℝ := Module.finrank ℚ K
  let e := (55 : ℝ)/12*n
  have hn : 0<n := by
    dsimp [n]
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hR₀ : 0≤R := by linarith
  refine ⟨C*R^e, by positivity, ?_⟩
  intro Z hZ
  have hZ₀ : 0≤Z := by linarith
  have hb : 0≤quarticBoxExponent K ρ := by
    unfold quarticBoxExponent
    positivity
  have hB : 2≤R*Z^(quarticBoxExponent K ρ) :=
    hR.trans (le_mul_of_one_le_right hR₀ (Real.one_le_rpow hZ hb))
  obtain ⟨hf,he⟩ := h _ hB
  refine ⟨hf,he.trans ?_⟩
  rw [Real.mul_rpow hR₀ (Real.rpow_nonneg hZ₀ _), ← Real.rpow_mul hZ₀, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ ?_) (by positivity)
  change (1/6+ρ)/n * ((55 : ℝ)/12*n)≤_
  calc
    _ = (55 : ℝ)/12*(1/6+ρ) := by field_simp
    _ ≤ _ := by linarith

end SelmerRank
