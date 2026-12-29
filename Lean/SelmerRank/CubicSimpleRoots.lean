import SelmerRank.LocalPolynomialLift
import SelmerRank.TameResidueField
import SelmerRank.LocalDensityBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

/-! Three distinct roots of the characteristic polynomial persist
near diag(0,1,-1) at each finite place of residue characteristic three. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank.CubicSimpleRoots

section Universal
variable {F E : Type} [CommRing F] [CommRing E]

def target (F : Type) [CommRing F] : Matrix (Fin 3) (Fin 3) F :=
  Matrix.diagonal ![0,1,-1]

def detPolynomial (A : Matrix (Fin 3) (Fin 3) F) : MvPolynomial (Fin 1) F :=
  (Matrix.scalar (Fin 3) (X (0:Fin 1)) - A.map C).det

theorem eval_detPolynomial (A : Matrix (Fin 3) (Fin 3) F) (x : Fin 1 → F) :
    MvPolynomial.eval x (detPolynomial A) = A.charpoly.eval (x 0) := by
  rw [detPolynomial, RingHom.map_det, Matrix.eval_charpoly]
  congr 1
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

theorem map_detPolynomial (φ : F →+* E) (A : Matrix (Fin 3) (Fin 3) F) :
    MvPolynomial.map φ (detPolynomial A) = detPolynomial (A.map φ) := by
  rw [detPolynomial,detPolynomial,RingHom.map_det]
  congr 1
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

theorem map_target (φ : F →+* E) : (target F).map φ = target E := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [target]

theorem detPolynomial_target (F : Type) [CommRing F] :
    detPolynomial (target F) = X 0 ^ 3 - X 0 := by
  simp [detPolynomial,target,Fin.prod_univ_three,Matrix.scalar_apply]
  ring

end Universal

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "M" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem lift (h3 : (3:k) = 0) (B : Matrix (Fin 3) (Fin 3) A)
    (hB : B.map φ = target k) (x : A) (hx : φ x ^ 3 - φ x = 0) :
    ∃ y : A, φ y = φ x ∧ B.charpoly.IsRoot y := by
  let p := fun _ : Fin 1 => detPolynomial B
  let a := fun _ : Fin 1 => x
  have hr : φ (MvPolynomial.eval a (detPolynomial B)) = 0 := by
    rw [eval_detPolynomial,←Polynomial.eval₂_at_apply,←Polynomial.eval_map,
      ←Matrix.charpoly_map,hB]
    change (target k).charpoly.eval (φ x) = 0
    rw [←eval_detPolynomial (target k) (fun _ => φ x),detPolynomial_target]
    simpa using hx
  obtain ⟨b,hb,he⟩ := regularPolynomial_local_lift v p a 0
    (fun i => by
      rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff]
      simp [p,hr]) (by
      rw [Matrix.det_fin_one]
      simp [p,map_detPolynomial,hB,detPolynomial_target,h3])
  refine ⟨b 0,?_,?_⟩
  · have hc := hb 0
    rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hc
    exact hc
  · exact (eval_detPolynomial B b).symm.trans (he 0)

def ThreeRoots {F : Type} [CommRing F] (p : Polynomial F) : Prop :=
  ∃ x : Fin 3 → F, Function.Injective x ∧ ∀ j, p.IsRoot (x j)

theorem roots (h3 : (3:k) = 0) (B : Matrix (Fin 3) (Fin 3) A)
    (hB : B.map φ = target k) :
    ThreeRoots (B.map (LocalIntegers v).subtype).charpoly := by
  let x : Fin 3 → A := ![0,1,-1]
  have hx (i) : φ (x i)^3 - φ (x i) = 0 := by
    fin_cases i <;> simp [x]
    ring
  have hn : (-1:k) ≠ 1 := by
    intro h
    apply (show (1:k) ≠ 0 from one_ne_zero)
    calc
      (1:k) = 3 + (-1-1) := by ring
      _ = 0 := by rw [h,h3,sub_self,add_zero]
  have hi : Function.Injective (fun i => φ (x i)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,hn,Ne.symm hn]
  choose y hy hr using fun j => lift v h3 B hB (x j) (hx j)
  rw [Matrix.charpoly_map]
  refine ⟨fun j => (y j : M),?_,fun j => (hr j).map (LocalIntegers v).subtype⟩
  intro i j he
  exact hi ((hy i).symm.trans ((congrArg φ (Subtype.ext he : y i = y j)).trans (hy j)))

theorem residue_neighborhood (x : A) :
    ∀ᶠ z in 𝓝 (x:M), ∃ y : A, (y:M) = z ∧ φ y = φ x := by
  have ho : IsOpen (LocalIntegers v : Set M) := Valued.isOpen_valuationSubring M
  let U : Set A := {y | y-x ∈ localResidueIdeal v 1}
  have hu : IsOpen U := (localResidueIdeal_open v 1).preimage (continuous_id.sub continuous_const)
  have he : (x:M) ∈ (Subtype.val '' U : Set M) := ⟨x, by simp [U],rfl⟩
  filter_upwards [(ho.isOpenMap_subtype_val U hu).mem_nhds he] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  refine ⟨y,rfl,?_⟩
  change y-x ∈ localResidueIdeal v 1 at hy
  rw [localResidueIdeal_one] at hy
  exact sub_eq_zero.mp ((map_sub φ (y:A) x).symm.trans
    ((IsLocalRing.residue_eq_zero_iff (R:=A) (y - x)).mpr hy))

theorem near_target (h3 : (3:k) = 0) :
    ∀ᶠ Z in 𝓝 (target M), ThreeRoots Z.charpoly := by
  have h (i j : Fin 3) : ∀ᶠ Z in 𝓝 (target M), ∃ y : A, (y:M) = Z i j ∧
      φ y = φ (target A i j) := by
    have ht := (continuous_id.matrix_elem i j).tendsto (target M)
    have he : ((target A i j):M) = target M i j :=
      congrArg (fun Z : Matrix (Fin 3) (Fin 3) M => Z i j) (map_target (LocalIntegers v).subtype)
    have hr := residue_neighborhood v (target A i j)
    rw [he] at hr
    exact ht.eventually hr
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))] with Z hZ
  choose y hy hφ using hZ
  have he : (Matrix.of y).map (LocalIntegers v).subtype = Z := Matrix.ext hy
  rw [←he]
  exact roots v h3 (Matrix.of y)
    ((show (Matrix.of y).map φ = (target A).map φ from Matrix.ext hφ).trans (map_target φ))

/-- The finite nonempty set of places at which to impose the open condition. -/
theorem above_three_finite (K : Type) [Field K] [NumberField K] :
    {v : FinitePrime K | (3:𝓞 K) ∈ v.asIdeal}.Finite := by
  have h : Ideal.span {(3:𝓞 K)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  exact (Ideal.finite_factors h).subset fun v hv => Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)

def aboveThree (K : Type) [Field K] [NumberField K] : Finset (FinitePrime K) :=
  (above_three_finite K).toFinset

@[simp] theorem mem_aboveThree : v ∈ aboveThree K ↔ (3:𝓞 K) ∈ v.asIdeal :=
  Set.Finite.mem_toFinset _

theorem aboveThree_nonempty (K : Type) [Field K] [NumberField K] : (aboveThree K).Nonempty := by
  have h : Ideal.span {(3:𝓞 K)} ≠ ⊤ := by
    intro h
    have he := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_top,Ideal.absNorm_span_singleton,
      show (3:𝓞 K) = ((3:ℕ):𝓞 K) by norm_num,
      Algebra.norm_natCast, RingOfIntegers.rank,Int.natAbs_pow,Int.natAbs_natCast] at he
    exact (one_lt_pow₀ (by decide : (1:ℕ) < 3) (show 0 < Module.finrank ℚ K from Module.finrank_pos).ne').ne he.symm
  obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal _ h
  have hp := (Ideal.span_singleton_le_iff_mem P).mp hle
  have hn : P ≠ ⊥ := by
    rintro rfl
    exact (by norm_num : (3:𝓞 K) ≠ 0) hp
  exact ⟨⟨P,hP.isPrime,hn⟩,(mem_aboveThree _).mpr hp⟩

theorem near_target_aboveThree (hv : v ∈ aboveThree K) :
    ∀ᶠ Z in 𝓝 (target M), ThreeRoots Z.charpoly := by
  apply near_target v
  simpa using (residue_nat_eq_zero_iff v 3).mpr (by simpa using (mem_aboveThree v).mp hv)

end SelmerRank.CubicSimpleRoots
