import SelmerRank.LocalSquareNeighborhood
import SelmerRank.LocalExtensionNorm

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def squareClassPrecision : ℕ := 2*localNatOrder v 2+1

abbrev valuationUnits := {u : (LocalField v)ˣ // localValuation v (u:LocalField v)=1}

def valuationUnitResidue (u : valuationUnits v) :
    LocalIntegers v ⧸ localResidueIdeal v (squareClassPrecision v) :=
  Ideal.Quotient.mk _ ⟨(u.1:LocalField v),u.2.le⟩

theorem valuationUnitResidue_same_squareClass (u w : valuationUnits v)
    (he : valuationUnitResidue v u = valuationUnitResidue v w) :
    squareClass u.1 = squareClass w.1 := by
  have hclose : localValuation v ((u.1:LocalField v)-(w.1:LocalField v)) ≤
      residueThreshold (squareClassPrecision v) :=
    Ideal.Quotient.eq.mp he
  have hw : (w.1:LocalField v) ≠ 0 := Units.ne_zero _
  have hdiv : localValuation v ((u.1:LocalField v)/(w.1:LocalField v)-1) ≤
      residueThreshold (squareClassPrecision v) := by
    rw [show (u.1:LocalField v)/(w.1:LocalField v)-1 =
      ((u.1:LocalField v)-(w.1:LocalField v))/(w.1:LocalField v) by field_simp,
      map_div₀,w.2,div_one]
    exact hclose
  obtain ⟨r,hr⟩ := square_of_close_one v _ hdiv
  have hr₀ : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at hr
    exact (div_ne_zero (Units.ne_zero u.1) hw) hr.symm
  have hs : u.1/w.1 ∈ squares (LocalField v) := by
    refine ⟨Units.mk0 r hr₀,?_⟩
    apply Units.ext
    simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_div_eq_div_val]
    exact hr
  have hs' : squareClass (u.1/w.1) = 1 := (QuotientGroup.eq_one_iff _).2 hs
  rw [map_div,div_eq_one] at hs'
  exact hs'

/-- Every square class is a valuation unit times a uniformizer to the
power zero or one. The arbitrary integral valuation is removed by a square. -/
theorem localSquareClass_representative (c : SquareClasses (LocalField v)) :
    ∃ (p : Fin 2) (u : valuationUnits v),
      c = squareClass ((finiteUnitsMap v (globalUniformizer v))^p.val*u.1) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (squares (LocalField v)) c
  let π := finiteUnitsMap v (globalUniformizer v)
  let k : ℤ := -(localValuation v (x:LocalField v)).log
  have hx : localValuation v (x:LocalField v) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero x)
  have hxk : localValuation v (x:LocalField v) = WithZero.exp (-k) := by
    rw [show -k=(localValuation v (x:LocalField v)).log by simp [k],WithZero.exp_log hx]
  have hπ (j : ℤ) : localValuation v ((π^j : (LocalField v)ˣ):LocalField v) = WithZero.exp (-j) := by
    dsimp [π]
    rw [← map_zpow]
    exact localValuation_uniformizer v j
  let y := π^(-k)*x
  have hy : localValuation v (y:LocalField v)=1 := by
    change localValuation v (((π^(-k) : (LocalField v)ˣ):LocalField v)*(x:LocalField v))=1
    rw [map_mul,hπ,hxk,neg_neg,← WithZero.exp_add,add_neg_cancel,WithZero.exp_zero]
  let p : Fin 2 := ⟨(k%2).toNat,by omega⟩
  have hp : k = 2*(k/2)+(p.val:ℤ) := by dsimp [p]; omega
  refine ⟨p,⟨y,hy⟩,?_⟩
  change squareClass x = squareClass (π^p.val*y)
  have hxy : x=π^k*y := by dsimp [y]; rw [← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]
  conv_lhs => rw [hxy,hp,zpow_add,zpow_mul',show (π^(k/2))^(2:ℤ)=(π^(k/2))^2 by norm_num]
  rw [mul_assoc,map_mul]
  rw [show squareClass ((π^(k/2))^2)=1 from (QuotientGroup.eq_one_iff _).2 ⟨π^(k/2),rfl⟩]
  rw [zpow_natCast]
  exact one_mul (squareClass (π^p.val*y))

/-- The actual multiplicative square-class group of a finite completion
is finite, also at primes above two. -/
theorem localSquareClasses_finite : Finite (SquareClasses (LocalField v)) := by
  let p := fun c => (localSquareClass_representative v c).choose
  let u := fun c => (localSquareClass_representative v c).choose_spec.choose
  have he (c : SquareClasses (LocalField v)) :
      c = squareClass ((finiteUnitsMap v (globalUniformizer v))^(p c).val*(u c).1) :=
    (localSquareClass_representative v c).choose_spec.choose_spec
  have hcard := localResidueQuotient_card v (squareClassPrecision v)
  let : Finite (LocalIntegers v ⧸ localResidueIdeal v (squareClassPrecision v)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)))
  apply Finite.of_injective (fun c => (p c,valuationUnitResidue v (u c)))
  intro c d hcd
  have hp : p c=p d := congrArg Prod.fst hcd
  have hu := valuationUnitResidue_same_squareClass v (u c) (u d) (congrArg Prod.snd hcd)
  rw [he c,he d,map_mul,map_mul,hp,hu]

end SelmerRank
