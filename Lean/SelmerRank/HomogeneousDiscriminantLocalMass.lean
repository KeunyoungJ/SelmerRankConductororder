import SelmerRank.HomogeneousDiscriminantSingular
import SelmerRank.QuadricExceptionalPlaces
import SelmerRank.RepresentationIdealSeries

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Polynomial IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField Topology

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def deepRegion (j : ℕ) : Set (Fin (n+1)→LocalIntegers v) :=
  {x | D.eval x∈localResidueIdeal v j}

theorem deepRegion_measurable (j : ℕ) : MeasurableSet (D.deepRegion v j) :=
  (localResidueIdeal_open v j).measurableSet.preimage (MvPolynomial.continuous_eval (D.poly _)).measurable

def smoothCoordinateRegion (i : Fin (n+1)) (j : ℕ) : Set (Fin (n+1)→LocalIntegers v) :=
  {x | D.eval x∈localResidueIdeal v j ∧ D.gradient i x∉localResidueIdeal v 1}

def smoothRegion (j : ℕ) : Set (Fin (n+1)→LocalIntegers v) :=
  ⋃ i : Fin (n+1),D.smoothCoordinateRegion v i j

theorem smoothCoordinateRegion_measurable (i : Fin (n+1)) (j : ℕ) :
    MeasurableSet (D.smoothCoordinateRegion v i j) :=
  (D.deepRegion_measurable v j).inter
    ((localResidueIdeal_open v 1).isClosed_compl.measurableSet.preimage
      (MvPolynomial.continuous_eval (MvPolynomial.pderiv i (D.poly _))).measurable)

theorem smoothCoordinateRegion_mass (i : Fin (n+1)) (j : ℕ) (hj : 0<j) :
    (localVectorHaar v (n+1)).real (D.smoothCoordinateRegion v i j)≤e/primeNorm v^j := by
  apply localVectorHaar_insertNth_bound v n i 0 (D.smoothCoordinateRegion v i j)
    (D.smoothCoordinateRegion_measurable v i j) _ (div_nonneg (by positivity) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let x := i.insertNth (α:=fun _=>LocalIntegers v) 0 y
  let P := mvPolynomialCoordinateSlice i x (D.poly (LocalIntegers v))
  have he (t : LocalIntegers v) : i.insertNth (α:=fun _=>LocalIntegers v) t y=Function.update x i t := by
    apply _root_.funext
    apply (i.forall_iff_succAbove (P:=fun k=>i.insertNth (α:=fun _=>LocalIntegers v) t y k=Function.update x i t k)).mpr
    constructor
    · rw [Fin.insertNth_apply_same,Function.update_self]
    · intro k
      rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _)]
      change y k=i.insertNth (α:=fun _=>LocalIntegers v) 0 y (i.succAbove k)
      rw [Fin.insertNth_apply_succAbove]
  have hset : {t : LocalIntegers v | i.insertNth (α:=fun _=>LocalIntegers v) t
      (fun k=>t*(0:Fin n→LocalIntegers v) k+y k)∈D.smoothCoordinateRegion v i j}=
      smoothPolynomialRegion v P j := by
    ext t
    have hh : (fun k=>t*(0:Fin n→LocalIntegers v) k+y k)=y := by funext k; simp
    change i.insertNth (α:=fun _=>LocalIntegers v) t (fun k=>t*(0:Fin n→LocalIntegers v) k+y k)∈D.smoothCoordinateRegion v i j ↔ _
    rw [hh,he]
    change MvPolynomial.eval (Function.update x i t) (D.poly _)∈localResidueIdeal v j ∧
      MvPolynomial.eval (Function.update x i t) (MvPolynomial.pderiv i (D.poly _))∉localResidueIdeal v 1 ↔ _
    rw [mem_localResidueIdeal,← mvPolynomialCoordinateSlice_eval,← mvPolynomialCoordinateSlice_derivative_eval,
      localResidueIdeal_one,IsLocalRing.notMem_maximalIdeal,adicCompletionIntegers.isUnit_iff_valued_eq_one]
    rfl
  rw [hset]
  exact polynomial_smooth_total_mass v P j e hj (mvPolynomialCoordinateSlice_degree_le D.poly_homogeneous i x)

theorem smoothRegion_mass (j : ℕ) (hj : 0<j) :
    (localVectorHaar v (n+1)).real (D.smoothRegion v j)≤(n+1)*e/primeNorm v^j := by
  unfold smoothRegion
  calc
    _ ≤ ∑ i : Fin (n+1),(localVectorHaar v (n+1)).real (D.smoothCoordinateRegion v i j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin (n+1),(e:ℝ)/primeNorm v^j := Finset.sum_le_sum fun i _=>D.smoothCoordinateRegion_mass v i j hj
    _ = _ := by simp; ring

def leadingOrder : ℕ := localNatOrder v (D.leading:LocalIntegers v)

theorem line_valuation (x : Fin (n+1)→LocalField v) :
    localValuation v (D.line x).leadingCoeff=residueThreshold (D.leadingOrder v) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hne : (D.leading:LocalField v)≠0 := Int.cast_ne_zero.mpr D.leading_ne_zero'
  rw [((D.line_top x).degree_leading hne).2]
  have hn : (D.leading:LocalIntegers v)≠0 := by
    intro hz
    apply hne
    change (LocalIntegers v).subtype (D.leading:LocalIntegers v)=0
    rw [hz,map_zero]
  exact_mod_cast localNatOrder_val v (D.leading:LocalIntegers v) hn

theorem deepRegion_mass (he : 0<e) (j k : ℕ) (hk : 0<k)
    (hj : D.leadingOrder v+1+e*(k-1)≤j) :
    (localVectorHaar v (n+1)).real (D.deepRegion v j)≤e/primeNorm v^k := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let a : Fin n→LocalIntegers v := fun i=>D.directionAt _ i.succ
  apply localVectorHaar_line_bound v n a (D.deepRegion v j) (D.deepRegion_measurable v j) _
    (div_nonneg (by positivity) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let x : Fin (n+1)→LocalField v := Fin.cons 0 (fun i=>(y i:LocalField v))
  let P := D.line x
  have hs : {t : LocalIntegers v | Fin.cons (α:=fun _=>LocalIntegers v) t (fun i=>t*a i+y i)∈D.deepRegion v j}=
      {t : LocalIntegers v | localValuation v (P.eval t)≤residueThreshold j} := by
    ext t
    change D.eval _∈localResidueIdeal v j ↔ _
    rw [mem_localResidueIdeal]
    change localValuation v ((LocalIntegers v).subtype (MvPolynomial.eval _ (D.poly _)))≤_ ↔ _
    rw [D.eval_map]
    change _ ↔ localValuation v ((D.line x).eval t)≤_
    rw [D.line_eval]
    have hco : (fun i=>(LocalIntegers v).subtype (Fin.cons (α:=fun _=>LocalIntegers v) t (fun i=>t*a i+y i) i))=
        (fun i=>D.directionAt (LocalField v) i*(t:LocalField v)+x i) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [D.directionAt_zero,x]
      | succ i =>
        change (LocalIntegers v).subtype (t*a i+y i)=D.directionAt (LocalField v) i.succ*(t:LocalField v)+(y i:LocalField v)
        rw [map_add,map_mul,show (LocalIntegers v).subtype (a i)=D.directionAt (LocalField v) i.succ from D.directionAt_map _ _]
        change (t:LocalField v)*D.directionAt (LocalField v) i.succ+(y i:LocalField v)=_
        rw [mul_comm (t:LocalField v)]
    rw [hco]
  rw [hs]
  exact polynomial_rootBalls_mass v P e j (D.leadingOrder v) k hk
    ((D.line_top x).degree_leading (Int.cast_ne_zero.mpr D.leading_ne_zero')).1 (D.line_valuation v x) hj

theorem leadingOrder_zero_of_residue (h : (D.leading:LocalResidue v)≠0) : D.leadingOrder v=0 := by
  by_contra hne
  have hm : (D.leading:LocalIntegers v)∈localResidueIdeal v 1 :=
    (localResidueIdeal_iff v 1 _).mpr (Or.inr (Nat.one_le_iff_ne_zero.mpr hne))
  rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff] at hm
  exact h (by exact_mod_cast hm)

def singularResidueRegion : Set (Fin (n+1)→LocalIntegers v) :=
  {x | D.singular (localVectorFieldResidue v (n+1) x)}

theorem gradient_map {R S : Type} [CommRing R] [CommRing S] (φ : R→+*S)
    (i : Fin (n+1)) (x : Fin (n+1)→R) :
    φ (D.gradient i x)=D.gradient i (fun j=>φ (x j)) := by
  unfold gradient
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id,
    MvPolynomial.eval₂_eq_eval_map,← MvPolynomial.pderiv_map,D.poly_map]

theorem singularResidueRegion_iff (x : Fin (n+1)→LocalIntegers v) :
    x∈D.singularResidueRegion v ↔ D.eval x∈localResidueIdeal v 1 ∧
      ∀ i,D.gradient i x∈localResidueIdeal v 1 := by
  change D.singular (fun i=>IsLocalRing.residue (LocalIntegers v) (x i)) ↔ _
  unfold singular eval
  rw [← D.eval_map]
  simp_rw [← D.gradient_map]
  rw [localResidueIdeal_one]
  exact and_congr (IsLocalRing.residue_eq_zero_iff _) (forall_congr' fun i=>IsLocalRing.residue_eq_zero_iff _)

theorem singularResidueRegion_mass (hn : 0<n) (he : 0<e)
    (hgood : (D.leading:LocalResidue v)≠0) (hres : (D.resultant:LocalResidue v)≠0) :
    (localVectorHaar v (n+1)).real (D.singularResidueRegion v)≤e*D.resultantPolynomial.totalDegree/primeNorm v^2 := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let S := Finset.univ.filter fun x : Fin (n+1)→LocalResidue v=>D.singular x
  have hset : D.singularResidueRegion v=localVectorFieldResidue v (n+1) ⁻¹' (S:Set _) := by
    ext x
    simp [singularResidueRegion,S]
  have hcount := D.singular_count hn he hgood hres
  have hq : (Fintype.card (LocalResidue v):ℝ)=primeNorm v := by
    rw [← Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  rw [hset]
  calc
    _ ≤ S.card/primeNorm v^(n+1) := localVectorFieldResidue_mass_le v (n+1) S
    _ ≤ e*D.resultantPolynomial.totalDegree*primeNorm v^(n-1)/primeNorm v^(n+1) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (primeNorm_pos v).le _)
      rw [← hq]
      exact_mod_cast hcount
    _ = _ := by
      rw [show n+1=(n-1)+2 by omega,pow_add]
      field_simp [(primeNorm_pos v).ne']

end SelmerRank.HomogeneousDiscriminant
