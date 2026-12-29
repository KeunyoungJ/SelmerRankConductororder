import SelmerRank.HigherHilbertSplit

/-! Divisors with local data at the ramified finite places. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open CubicDivisor
variable {L : Type} [Field L] [NumberField L] (R : Finset (FinitePrime L))
variable {A : R → Type} [∀ w, CommGroup (A w)] (o : ∀ w, A w →* Multiplicative ℤ)

def quadraticDivisor : Subgroup ((NFFractionalIdeal L)ˣ × ((w : R) → A w)) where
  carrier := {x | ∀ w : R, FractionalIdeal.count L w.val x.1.val = (o w (x.2 w)).toAdd}
  one_mem' := by
    intro w
    change FractionalIdeal.count L w.val 1 = (o w 1).toAdd
    rw [FractionalIdeal.count_one,map_one]
    rfl
  mul_mem' {x y} hx hy := by
    intro w
    change FractionalIdeal.count L w.val (x.1.val * y.1.val) = (o w (x.2 w * y.2 w)).toAdd
    rw [FractionalIdeal.count_mul _ _ x.1.ne_zero y.1.ne_zero,hx w,hy w,map_mul]
    rfl
  inv_mem' {x} hx := by
    intro w
    change FractionalIdeal.count L w.val (x.1⁻¹).val = (o w (x.2 w)⁻¹).toAdd
    rw [Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,hx w,map_inv]
    rfl

local notation "B" => quadraticDivisor R o

def quadraticForget : B →* (NFFractionalIdeal L)ˣ :=
  (MonoidHom.fst _ _).comp (B).subtype

def quadraticComponent (w : R) : B →* A w where
  toFun x := x.val.2 w
  map_one' := rfl
  map_mul' _ _ := rfl

def quadraticExponent (x : B) (w : FinitePrime L) : ℤ :=
  FractionalIdeal.count L w (quadraticForget R o x).val

theorem quadratic_exponent_component (x : B) (w : R) :
    quadraticExponent R o x w.val = (o w (quadraticComponent R o w x)).toAdd := x.property w

theorem quadratic_exponent_cofinite (x : B) : ∀ᶠ w in cofinite, quadraticExponent R o x w = 0 :=
  FractionalIdeal.finite_factors _

theorem quadratic_exponent_mul (x y : B) (w : FinitePrime L) :
    quadraticExponent R o (x * y) w = quadraticExponent R o x w + quadraticExponent R o y w :=
  FractionalIdeal.count_mul L w (quadraticForget R o x).ne_zero (quadraticForget R o y).ne_zero

theorem quadratic_exponent_div (x y : B) (w : FinitePrime L) :
    quadraticExponent R o (x / y) w = quadraticExponent R o x w - quadraticExponent R o y w := by
  rw [div_eq_mul_inv,quadratic_exponent_mul,sub_eq_add_neg]
  simp only [quadraticExponent,map_inv,Units.val_inv_eq_inv_val,FractionalIdeal.count_inv]

theorem quadratic_divisor_ext {x y : B} (he : ∀ w, quadraticExponent R o x w = quadraticExponent R o y w)
    (hc : ∀ w, quadraticComponent R o w x = quadraticComponent R o w y) : x = y :=
  Subtype.ext (Prod.ext (Units.ext (fractionalIdeal_eq_of_counts x.val.1.ne_zero y.val.1.ne_zero he))
    (funext hc))

def quadraticAssemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : (w : R) → A w) (ha : ∀ w : R, f w.val = (o w (a w)).toAdd) : B :=
  ⟨(Units.mk0 (∏ᶠ w : FinitePrime L,(w.asIdeal : NFFractionalIdeal L)^f w)
      (finprod_ne_zero fun w => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)),a),
    fun w => (FractionalIdeal.count_finprod L w.val f hf).trans (ha w)⟩

theorem quadratic_exponent_assemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : (w : R) → A w) (ha : ∀ w : R, f w.val = (o w (a w)).toAdd)
    (w : FinitePrime L) : quadraticExponent R o (quadraticAssemble R o f hf a ha) w = f w :=
  FractionalIdeal.count_finprod L w f hf

theorem quadratic_component_assemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : (w : R) → A w) (ha : ∀ w : R, f w.val = (o w (a w)).toAdd)
    (w : R) : quadraticComponent R o w (quadraticAssemble R o f hf a ha) = a w := rfl

variable (f : ∀ w, Lˣ →* A w)

def quadraticDiagonal (hf : ∀ w x, ordPrime L w.val x = (o w (f w x)).toAdd) : Lˣ →* B where
  toFun x := ⟨(singleton L x,fun w => f w x),fun w => (ordPrime_eq_count w.val x).symm.trans (hf w x)⟩
  map_one' := Subtype.ext (Prod.ext (map_one (singleton L)) (funext fun w => map_one (f w)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (singleton L) x y)
    (funext fun w => map_mul (f w) x y))

variable (hf : ∀ w x, ordPrime L w.val x = (o w (f w x)).toAdd)

theorem quadratic_exponent_diagonal (x : Lˣ) (w : FinitePrime L) :
    quadraticExponent R o (quadraticDiagonal R o f hf x) w = ordPrime L w x := (ordPrime_eq_count w x).symm

theorem quadratic_component_diagonal (x : Lˣ) (w : R) :
    quadraticComponent R o w (quadraticDiagonal R o f hf x) = f w x := rfl

theorem quadratic_forget_finite (h : ∀ w, Finite (o w).ker) : Finite (quadraticForget R o).ker := by
  have hz (x : (quadraticForget R o).ker) (w : R) :
      quadraticComponent R o w x.val ∈ (o w).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    rw [←quadratic_exponent_component,quadraticExponent,show quadraticForget R o x.val = 1 from x.property]
    exact FractionalIdeal.count_one _ _
  let b := fun x : (quadraticForget R o).ker => fun w : R =>
    (⟨quadraticComponent R o w x.val,hz x w⟩ : (o w).ker)
  apply Finite.of_injective b
  intro x y he
  apply Subtype.ext
  apply quadratic_divisor_ext R o
  · intro w
    rw [quadraticExponent,quadraticExponent,show quadraticForget R o x.val = 1 from x.property,
      show quadraticForget R o y.val = 1 from y.property]
  · intro w
    exact congrArg Subtype.val (congrFun he w)

include hf in
theorem quadratic_diagonal_index (h : ∀ w, Finite (o w).ker) :
    (quadraticDiagonal R o f hf).range.index ≠ 0 ∧
    (quadraticDiagonal R o f hf).ker ≤ (singleton L).ker ∧
    (quadraticDiagonal R o f hf).ker.relIndex (singleton L).ker ≠ 0 := by
  let g := quadraticDiagonal R o f hf
  let a := quadraticForget R o
  let : Finite a.ker := quadratic_forget_finite R o h
  have he : a.comp g = singleton L := rfl
  refine ⟨?_,?_,?_⟩
  · rw [←relIndex_top_right,←CubicNormIndex.index_factor a g.range ⊤ le_top,inf_top_eq,
      MonoidHom.map_range,he,singleton_range]
    apply mul_ne_zero
    · exact index_ne_zero_of_finite
    · have h' : (ClassGroup.mk L (R:=𝓞 L)).ker.index ≠ 0 := by
        rw [index_ker]
        exact Nat.card_pos.ne'
      exact fun hz => h' (index_eq_zero_of_relIndex_eq_zero hz)
  · intro x hx
    rw [MonoidHom.mem_ker,←he,MonoidHom.comp_apply,show g x = 1 from hx,map_one]
  · have h' : (singleton L).ker.map g ≤ a.ker := by
      rw [Subgroup.map_le_iff_le_comap,MonoidHom.comap_ker,he]
    rw [relIndex_ker]
    let : Finite ((CubicDivisor.singleton L).ker.map g) := Finite.of_injective (inclusion h') (inclusion_injective h')
    exact Nat.card_pos.ne'

end SelmerRank.HigherRecord

