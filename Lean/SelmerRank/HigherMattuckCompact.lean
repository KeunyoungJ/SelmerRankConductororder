import SelmerRank.HigherMattuckDistance
import SelmerRank.LocalPolynomialLift

/-! Compact affine charts and an open separation of the diagonal by slope equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve MvPolynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "φ" => IsLocalRing.residue A
local notation "w" => ValuationSubring.valuation (LocalIntegers v)
variable (W : WeierstrassCurve (LocalIntegers v))
local notation "E" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))

def formalShell (b : L) : Set (L × L) :=
  {x | w x.1 ≤ w b ^ 2 ∧ w x.2 ≤ w b ^ 3 ∧ (E).toAffine.Equation x.1 x.2}

theorem formal_shell_compact (b : L) : IsCompact (formalShell v W b) := by
  have hb (b : L) : IsCompact {x : L | w x ≤ w b} := by
    have he : {x : L | w x ≤ w b} = (fun x : L => x*b) '' (A:Set L) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,ha⟩ := ((A).valuation_le_iff x b).mp hx
        exact ⟨a,a.property,ha⟩
      · rintro ⟨a,ha,rfl⟩
        exact ((A).valuation_le_iff _ _).mpr ⟨⟨a,ha⟩,rfl⟩
    rw [he]
    exact (localRing_isCompact v).image (continuous_id.mul continuous_const)
  have he : IsClosed {x : L × L | (E).toAffine.Equation x.1 x.2} := by
    simp only [Affine.equation_iff]
    apply isClosed_eq <;> fun_prop
  have hs : formalShell v W b = ({x : L | w x ≤ w (b^2)} ×ˢ {x : L | w x ≤ w (b^3)}) ∩
      {x | (E).toAffine.Equation x.1 x.2} := by ext x; simp [formalShell,and_assoc]
  rw [hs]
  exact ((hb _).prod (hb _)).inter_right he

def formalBadSlope (r : L) (p : L × L) : Set (L × L) :=
  {x | ∃ l : A, ((l:L)*r⁻¹)*(x.1-p.1) = x.2-(E).toAffine.negY p.1 p.2 ∧
    ((l:L)*r⁻¹)*(x.2-p.2) = slopeFactor E x.1 x.2 p.1}

theorem formal_bad_slope_closed (r : L) (p : L × L) : IsClosed (formalBadSlope v W r p) := by
  let S : Set ((L × L) × A) := {z |
    ((z.2:L)*r⁻¹)*(z.1.1-p.1) = z.1.2-(E).toAffine.negY p.1 p.2 ∧
    ((z.2:L)*r⁻¹)*(z.1.2-p.2) = slopeFactor E z.1.1 z.1.2 p.1}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_and]
    unfold slopeFactor
    exact IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) (by fun_prop))
  have he : formalBadSlope v W r p = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨l,h⟩
      exact ⟨(x,l),h,rfl⟩
    · rintro ⟨⟨x,l⟩,h,rfl⟩
      exact ⟨l,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem formal_bad_slope_avoided (r : L) (p : L × L) (hp : (E).toAffine.Nonsingular p.1 p.2) :
    p ∉ formalBadSlope v W r p := by
  rintro ⟨l,h₁,h₂⟩
  have h' := (slope_unique E p.1 p.2 p.1 _ ((l:L)*r⁻¹) hp
    ((Affine.nonsingular_neg _ _).mpr hp) h₁ (by rw [Affine.negY_negY]; exact h₂)).1
  exact h' ⟨rfl,(Affine.negY_negY _ _).symm⟩

theorem formal_close_points (r : L) (hr : 0 < w r) (hr' : w r < 1)
    (x p : L × L) (hx : (E).toAffine.Nonsingular x.1 x.2) (hp : (E).toAffine.Nonsingular p.1 p.2)
    (hx' : w x.1 ≤ (w r)⁻¹^2) (hp' : w p.1 ≤ (w r)⁻¹^2)
    (he : x ∉ formalBadSlope v W r p) :
    Affine.Point.some x.1 x.2 hx - Affine.Point.some p.1 p.2 hp ∈ formalSubgroup A W (w r) := by
  by_contra hn
  obtain ⟨l,hl,h₁,h₂⟩ := formal_slope_bounded A W r hr hr' _ _ _ _ hx hp hx' hp' hn
  let a : A := ⟨l*r,((A).valuation_le_one_iff _).mp (by
    rw [map_mul]
    exact (mul_le_mul' hl le_rfl).trans_eq (inv_mul_cancel₀ hr.ne'))⟩
  have ha : (a:L)*r⁻¹=l := mul_inv_cancel_right₀ ((w).pos_iff.mp hr) _
  exact he ⟨a,by rw [ha]; exact h₁,by rw [ha]; exact h₂⟩

def formalShellPoint (hE : (E).IsElliptic) (b : L) (x : formalShell v W b) : P :=
  .some x.val.1 x.val.2 (Affine.equation_iff_nonsingular.mp x.property.2.2)

def formalCoset (hE : (E).IsElliptic) (b r : L) (x : formalShell v W b) :
    P ⧸ formalSubgroup A W (w r) :=
  QuotientAddGroup.mk (formalShellPoint v W hE b x)

theorem formal_coset_local (hE : (E).IsElliptic) (b r : L) (hr : 0 < w r)
    (hr' : w r < 1) (hb : w b ≤ (w r)⁻¹) :
    IsLocallyConstant (formalCoset v W hE b r) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  have hx : (E).toAffine.Nonsingular x.val.1 x.val.2 :=
    Affine.equation_iff_nonsingular.mp x.property.2.2
  refine ⟨Subtype.val ⁻¹' (formalBadSlope v W r x.val)ᶜ,
    (formal_bad_slope_closed v W r x.val).isOpen_compl.preimage continuous_subtype_val,
    formal_bad_slope_avoided v W r _ hx,?_⟩
  intro y hy
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact formal_close_points v W r hr hr' _ _ (Affine.equation_iff_nonsingular.mp y.property.2.2)
    hx (y.property.1.trans (pow_le_pow_left₀ zero_le hb _))
    (x.property.1.trans (pow_le_pow_left₀ zero_le hb _)) hy

theorem formal_index_finite (hE : (E).IsElliptic) (r : L) (hr : 0 < w r)
    (hr' : w r < 1) : Finite (P ⧸ formalSubgroup A W (w r)) := by
  let b := r⁻¹
  let : CompactSpace (formalShell v W b) := isCompact_iff_compactSpace.mp (formal_shell_compact v W b)
  have hb : w b = (w r)⁻¹ := map_inv₀ _ _
  have hf := (formal_coset_local v W hE b r hr hr' hb.le).range_finite
  apply Set.finite_univ_iff.mp
  apply (hf.insert 0).subset
  rintro q _
  induction q using QuotientAddGroup.induction_on with
  | _ Q =>
    by_cases hq : Q ∈ formalSubgroup A W (w r)
    · exact Or.inl (QuotientAddGroup.eq_zero_iff Q |>.mpr hq)
    cases Q with
    | zero => exact (hq (zero_mem _)).elim
    | some x y h =>
      obtain ⟨hx,hy⟩ := formal_chart_bounded A W r hr hr' x y h hq
      rw [←hb] at hx hy
      exact Or.inr ⟨⟨(x,y),hx,hy,h.1⟩,rfl⟩

end SelmerRank.HigherRecord
