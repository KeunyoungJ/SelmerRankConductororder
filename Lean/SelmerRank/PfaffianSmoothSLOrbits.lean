import SelmerRank.PfaffianSmoothIntegralOrbits

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def pfaffianIntegralSLOrbit (a b : Fin 50→LocalIntegers v) : Prop :=
  ∃ (g : Matrix (Fin 5) (Fin 5) (LocalField v)) (h : Matrix (Fin 5) (Fin 5) (LocalField v)),
    localGL v g ∧ localGL v h ∧ g.det=1 ∧ h.det=1 ∧
      pfaffianVectorTransform ((LocalIntegers v).subtype ∘ a) g h=(LocalIntegers v).subtype ∘ b

theorem pfaffianChartStep_integralSLOrbit {a b : Fin 50→LocalIntegers v}
    (he : pfaffianChartStep a b) : pfaffianIntegralSLOrbit v a b := by
  obtain ⟨t,rfl⟩ := he
  let φ := (LocalIntegers v).subtype
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  refine ⟨g.map φ,h.map φ,localGL_of_integral v g (hg ▸ isUnit_one),
    localGL_of_integral v h (hh ▸ isUnit_one),?_,?_,?_⟩
  · change (φ.mapMatrix g).det=1
    rw [←φ.map_det,hg,map_one]
  · change (φ.mapMatrix h).det=1
    rw [←φ.map_det,hh,map_one]
  · funext i
    change pfaffianVectorTransform (φ ∘ a) (g.map φ) (h.map φ) i=φ (eval t (pfaffianSLChart a i))
    rw [MvPolynomial.map_eval]
    have he := pfaffianSLChart_action φ a (φ ∘ t) i
    rw [he]
    dsimp [g,h]
    rw [slChart_map,slChart_map]
    rfl

theorem pfaffianIntegralSLOrbit_refl (a : Fin 50→LocalIntegers v) : pfaffianIntegralSLOrbit v a a :=
   ⟨1,1,localGL_one v,localGL_one v,det_one,det_one,pfaffianVectorTransform_one _⟩

theorem pfaffianIntegralSLOrbit_symm {a b : Fin 50→LocalIntegers v}
    (he' : pfaffianIntegralSLOrbit v a b) : pfaffianIntegralSLOrbit v b a := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨g,h,hg,hh,hgd,hhd,he⟩ := he'
  have hug : IsUnit g.det := hgd ▸ isUnit_one
  have huh : IsUnit h.det := hhd ▸ isUnit_one
  have hgi : g*g⁻¹=1 := Matrix.mul_nonsing_inv _ hug
  have hhi : h*h⁻¹=1 := Matrix.mul_nonsing_inv _ huh
  refine ⟨g⁻¹,h⁻¹,localGL_inv v hg,localGL_inv v hh,?_,?_,?_⟩
  · have hd := congrArg Matrix.det hgi
    rw [det_mul,hgd,one_mul,det_one] at hd
    exact hd
  · have hd := congrArg Matrix.det hhi
    rw [det_mul,hhd,one_mul,det_one] at hd
    exact hd
  · rw [←he,pfaffianVectorTransform_mul,hgi,hhi,pfaffianVectorTransform_one]

theorem pfaffianIntegralSLOrbit_trans {a b c : Fin 50→LocalIntegers v}
    (ih₁ : pfaffianIntegralSLOrbit v a b) (ih₂ : pfaffianIntegralSLOrbit v b c) :
    pfaffianIntegralSLOrbit v a c := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨g,h,hg,hh,hgd,hhd,he⟩ := ih₁
  obtain ⟨g',h',hg',hh',hgd',hhd',he'⟩ := ih₂
  refine ⟨g*g',h*h',localGL_mul v hg hg',localGL_mul v hh hh',?_,?_,?_⟩
  · rw [det_mul,hgd,hgd',one_mul]
  · rw [det_mul,hhd,hhd',one_mul]
  · rw [←pfaffianVectorTransform_mul,he,he']


/-- A finite chain of integral chart moves is an actual integral
SL(5) x SL(5) orbit equivalence in the local field. -/
theorem pfaffianChartEquiv_integralSLOrbit {a b : Fin 50→LocalIntegers v}
    (he : Relation.EqvGen pfaffianChartStep a b) : pfaffianIntegralSLOrbit v a b := by
  induction he with
  | rel a b hr => exact pfaffianChartStep_integralSLOrbit v hr
  | refl a => exact pfaffianIntegralSLOrbit_refl v a
  | symm a b _ ih => exact pfaffianIntegralSLOrbit_symm v ih
  | trans a b c _ _ ih₁ ih₂ => exact pfaffianIntegralSLOrbit_trans v ih₁ ih₂

/-- Uniform count of distinct actual smooth integral SL orbits at
sufficiently large finite primes. -/
theorem pfaffian_smoothSLOrbit_count (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (30:LocalResidue w)≠0 → (1296:LocalResidue w)≠0 → (46656:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ {O : Type} [Fintype O] (a : O→Fin 50→LocalIntegers w) (A B : LocalIntegers w),
      (∀ o,(pfaffianActualInvariantPair hD N₀).evalA (a o)=A ∧
        (pfaffianActualInvariantPair hD N₀).evalB (a o)=B) →
      (∀ o,(pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers w) ∘ a o)=0 ∧
        ¬(pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers w) ∘ a o)) →
      (∀ o o',o≠o'→¬pfaffianIntegralSLOrbit w (a o) (a o')) →
      Fintype.card O≤C := by
  obtain ⟨C,N,h⟩ := pfaffian_smoothIntegralOrbit_count (K:=K) hInv hD N₀
  refine ⟨C,N,?_⟩
  intro w hu hA hB hq O _ a A B hI hs hd
  exact h w hu hA hB hq a A B hI hs
    (fun o o' hne he=>hd o o' hne (pfaffianChartEquiv_integralSLOrbit w he))

end SelmerRank
