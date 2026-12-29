import SelmerRank.GraphFieldHeight

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal.Graph

variable {K : Type} [Field K] [NumberField K]

abbrev PrimeValuationRing (v : FinitePrime K) := (v.valuation K).valuationSubring
abbrev PrimeResidue (v : FinitePrime K) := IsLocalRing.ResidueField (PrimeValuationRing v)

structure NormalizedVector (v : FinitePrime K) {ι : Type} (x : ι → K) where
  coordinates : ι → PrimeValuationRing v
  scale : Kˣ
  pivot : ι
  represents : ∀ i, (coordinates i : K) = (scale:K)*x i
  pivot_eq : coordinates pivot = 1

/-- Choose a maximal valuation coordinate to normalize a projective vector at v. -/
def normalizeVector (v : FinitePrime K) {ι : Type} [Finite ι] (x : ι → K)
    (hx : x ≠ 0) : NormalizedVector v x := by
  let i := (Function.ne_iff.mp hx).choose
  have hi : x i ≠ 0 := (Function.ne_iff.mp hx).choose_spec
  let : Nonempty ι := ⟨i⟩
  let k := (Finite.exists_max (fun j => v.valuation K (x j))).choose
  have hk := (Finite.exists_max (fun j => v.valuation K (x j))).choose_spec
  have hkn : x k ≠ 0 := (v.valuation K).ne_zero_iff.mp
    ((zero_lt_iff.mpr ((v.valuation K).ne_zero_iff.mpr hi)).trans_le (hk i)).ne'
  let u : Kˣ := (Units.mk0 (x k) hkn)⁻¹
  refine ⟨fun j => ⟨(u:K)*x j,?_⟩,u,k,fun _ => rfl,?_⟩
  · change v.valuation K ((u:K)*x j) ≤ 1
    rw [map_mul,show (u:K) = (x k)⁻¹ from rfl,map_inv₀]
    exact inv_mul_le_one₀ (zero_lt_iff.mpr ((v.valuation K).ne_zero_iff.mpr hkn)) |>.mpr (hk j)
  · apply Subtype.ext
    change (x k)⁻¹ * x k = 1
    exact inv_mul_cancel₀ hkn

theorem residue_eq_zero_iff_valuation (v : FinitePrime K) (a : PrimeValuationRing v) :
    IsLocalRing.residue _ a = 0 ↔ v.valuation K (a:K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,(v.valuation K).mem_maximalIdeal_iff]

theorem residue_ne_zero_iff_valuation (v : FinitePrime K) (a : PrimeValuationRing v) :
    IsLocalRing.residue _ a ≠ 0 ↔ v.valuation K (a:K) = 1 := by
  rw [ne_eq,residue_eq_zero_iff_valuation,not_lt]
  exact ⟨fun h => le_antisymm a.property h,fun h => h.ge⟩

theorem valuation_ne_one_iff_order_ne_zero (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≠ 1 ↔ coeffOrder v x ≠ 0 := by
  rw [valuation_eq_exp_coeffOrder v hx,← WithZero.exp_zero,ne_eq,WithZero.exp_inj,neg_eq_zero]

theorem normalizedPair_marked (v : FinitePrime K) {u : K} (hu : u ≠ 0 ∧ u ≠ 1)
    (r : NormalizedVector v (fun b : Bool => if b then u else 1)) :
    let a := r.coordinates true
    let b := r.coordinates false
    let red := IsLocalRing.residue (PrimeValuationRing v)
    (red a = 0 ∨ red b = 0 ∨ red a = red b) ↔ v ∈ markedRadicalSupport u := by
  let a := r.coordinates true
  let b := r.coordinates false
  let red := IsLocalRing.residue (PrimeValuationRing v)
  have ha : (a:K) = (r.scale:K)*u := by simpa [a] using r.represents true
  have hb : (b:K) = (r.scale:K) := by simpa [b] using r.represents false
  have hab : a = 1 ∨ b = 1 := by
    cases hp : r.pivot with
    | false =>
      have h := r.pivot_eq
      rw [hp] at h
      exact Or.inr h
    | true =>
      have h := r.pivot_eq
      rw [hp] at h
      exact Or.inl h
  change (red a = 0 ∨ red b = 0 ∨ red a = red b) ↔ _
  rw [← not_iff_not,not_or,not_or,markedRadicalSupport,Finset.mem_union,
    mem_coeffSupport,mem_coeffSupport,← valuation_ne_one_iff_order_ne_zero v hu.1,
    ← valuation_ne_one_iff_order_ne_zero v (sub_ne_zero.mpr hu.2.symm)]
  have hsub : red a ≠ red b ↔ v.valuation K (↑(b-a):K) = 1 := by
    rw [ne_comm,← sub_ne_zero,← map_sub,residue_ne_zero_iff_valuation]
  change (IsLocalRing.residue _ a ≠ 0 ∧ IsLocalRing.residue _ b ≠ 0 ∧ red a ≠ red b) ↔ _
  rw [residue_ne_zero_iff_valuation,residue_ne_zero_iff_valuation,hsub,not_or,not_ne_iff,not_ne_iff]
  change (v.valuation K (a:K) = 1 ∧ v.valuation K (b:K) = 1 ∧ v.valuation K ((b:K)-(a:K)) = 1) ↔ _
  rw [ha,hb,map_mul,← mul_one_sub,map_mul]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    simpa [h₂] using And.intro h₁ h₃
  · rintro ⟨h₁,h₂⟩
    have hs : v.valuation K (r.scale:K) = 1 := by
      rcases hab with h|h
      · have hh := congrArg (fun t : PrimeValuationRing v => v.valuation K (t:K)) h
        change v.valuation K (a:K) = v.valuation K (1:K) at hh
        rw [map_one] at hh
        rwa [ha,map_mul,h₁,mul_one] at hh
      · have hh := congrArg (fun t : PrimeValuationRing v => v.valuation K (t:K)) h
        change v.valuation K (b:K) = v.valuation K (1:K) at hh
        rw [map_one] at hh
        rwa [hb] at hh
    simp [hs,h₁,h₂]

variable {n : ℕ} [NeZero n]

omit [NumberField K] [NeZero n] in
theorem fieldFrameVector_ne (x : Fin n → K) (hx : affine x ≠ 0) (d : Factor n) :
    fieldFrameVector x d ≠ 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  exact fun he => fieldFrameVector_pivot_ne x k hk d (congrFun he (pack k d))

def localGraphFactor (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) (d : Factor n) :
    NormalizedVector v (fieldFrameVector x d) :=
  normalizeVector v _ (fieldFrameVector_ne x hx d)

def localGraphCoordinates (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    Index n → PrimeValuationRing v :=
  fun k => ∏ d, (localGraphFactor v x hx d).coordinates (pack k d)

def localGraphPivot (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) : Index n :=
  unpack (fun d => (localGraphFactor v x hx d).pivot)

omit [NeZero n] in
theorem localGraphCoordinates_pivot (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    localGraphCoordinates v x hx (localGraphPivot v x hx) = 1 := by
  simp [localGraphCoordinates,localGraphPivot,NormalizedVector.pivot_eq]

omit [NeZero n] in
theorem localGraphCoordinates_represents (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (k : Index n) :
    (localGraphCoordinates v x hx k : K) =
      ((∏ d, (localGraphFactor v x hx d).scale : Kˣ):K)*affine x k := by
  change (algebraMap (PrimeValuationRing v) K) _ = _
  simp only [localGraphCoordinates,map_prod,show ∀ d, algebraMap (PrimeValuationRing v) K
    ((localGraphFactor v x hx d).coordinates (pack k d)) =
      ((localGraphFactor v x hx d).scale:K)*fieldFrameVector x d (pack k d) from
    fun d => (localGraphFactor v x hx d).represents _,
    Finset.prod_mul_distrib,← Units.coeHom_apply,map_prod]
  congr 1
  symm
  simpa only [unpack_pack,affine,fieldFrameVector] using segre_factor x (fun _ => 1) (directions x) (pack k)

omit [NeZero n] in
theorem localGraphCoordinates_normalized (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    let k := localGraphPivot v x hx
    affine x k ≠ 0 ∧
      (fun l => (localGraphCoordinates v x hx l : K)) = (affine x k)⁻¹ • affine x := by
  let k := localGraphPivot v x hx
  let u := ∏ d, (localGraphFactor v x hx d).scale
  have he := localGraphCoordinates_represents v x hx k
  rw [localGraphCoordinates_pivot] at he
  change (1:K) = (u:K)*affine x k at he
  have hk : affine x k ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact one_ne_zero he
  refine ⟨hk,?_⟩
  funext l
  rw [localGraphCoordinates_represents,Pi.smul_apply,smul_eq_mul]
  have hu : (u:K) = (affine x k)⁻¹ := by
    apply mul_right_cancel₀ hk
    rw [← he,inv_mul_cancel₀ hk]
  rw [hu]

omit [NeZero n] in
/-- Contact with the marked boundary after reduction agrees with the
original radical supports. The four auxiliary projective factors all have
a unit pivot, including over primes at which the raw formulas vanish. -/
theorem localGraphCoordinates_contact (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hreg : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    marked (IsLocalRing.residue (PrimeValuationRing v) ∘ localGraphCoordinates v x hx) ↔
      ∃ i, v ∈ markedRadicalSupport (x i) := by
  let red := IsLocalRing.residue (PrimeValuationRing v)
  let a (i : Fin n) := red ((localGraphFactor v x hx (.inl i)).coordinates true)
  let b (i : Fin n) := red ((localGraphFactor v x hx (.inl i)).coordinates false)
  let w : Directions n (PrimeResidue v) :=
    ⟨red ∘ (localGraphFactor v x hx (.inr .zero)).coordinates,
     red ∘ (localGraphFactor v x hx (.inr .pole)).coordinates,
     red ∘ (localGraphFactor v x hx (.inr .one)).coordinates,
     red ∘ (localGraphFactor v x hx (.inr .diagonal)).coordinates⟩
  have he : red ∘ localGraphCoordinates v x hx = segre a b w := by
    funext k
    rw [Function.comp_apply,localGraphCoordinates,map_prod]
    conv_rhs => rw [← unpack_pack k,segre_factor]
    apply Finset.prod_congr rfl
    intro d _
    rcases d with i | (d|d|d|d)
    · cases pack k (.inl i) <;> simp [factorValue,a,b]
    all_goals rfl
  have hn : red ∘ localGraphCoordinates v x hx ≠ 0 := by
    intro h
    have hh := congrFun h (localGraphPivot v x hx)
    simp [localGraphCoordinates_pivot] at hh
  rw [he,marked_segre_iff _ _ _ (he ▸ hn)]
  exact exists_congr fun i => normalizedPair_marked v (hreg i) (localGraphFactor v x hx (.inl i))

end SelmerRank
