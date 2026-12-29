import SelmerRank.QuadricSmoothIntegralOrbits

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quadricIntegralSLOrbit (a b : Fin 20→LocalIntegers v) : Prop :=
  ∃ (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
    localGL v g ∧ localGL v h ∧ g.det=1 ∧ h.det=1 ∧
      quadricVectorTransform ((LocalIntegers v).subtype ∘ a) g h=(LocalIntegers v).subtype ∘ b

theorem quadricChartStep_integralSLOrbit {a b : Fin 20→LocalIntegers v}
    (he : quadricChartStep a b) : quadricIntegralSLOrbit v a b := by
  obtain ⟨t,rfl⟩ := he
  let φ := (LocalIntegers v).subtype
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  refine ⟨g.map φ,h.map φ,localGL_of_integral v g (hg ▸ isUnit_one),
    localGL_of_integral v h (hh ▸ isUnit_one),?_,?_,?_⟩
  · change (φ.mapMatrix g).det=1
    rw [←φ.map_det,hg,map_one]
  · change (φ.mapMatrix h).det=1
    rw [←φ.map_det,hh,map_one]
  · funext i
    change quadricVectorTransform (φ ∘ a) (g.map φ) (h.map φ) i=φ (eval t (quadricSLChart a i))
    rw [MvPolynomial.map_eval]
    have he := quadricSLChart_action φ a (φ ∘ t) i
    rw [he]
    dsimp [g,h]
    rw [slChart_map,slChart_map]
    rfl

theorem quadricIntegralSLOrbit_refl (a : Fin 20→LocalIntegers v) : quadricIntegralSLOrbit v a a :=
   ⟨1,1,localGL_one v,localGL_one v,det_one,det_one,quadricVectorTransform_one _⟩

theorem quadricIntegralSLOrbit_symm {a b : Fin 20→LocalIntegers v}
    (he' : quadricIntegralSLOrbit v a b) : quadricIntegralSLOrbit v b a := by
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
  · rw [←he,quadricVectorTransform_mul,hgi,hhi,quadricVectorTransform_one]

theorem quadricIntegralSLOrbit_trans {a b c : Fin 20→LocalIntegers v}
    (ih₁ : quadricIntegralSLOrbit v a b) (ih₂ : quadricIntegralSLOrbit v b c) :
    quadricIntegralSLOrbit v a c := by
  obtain ⟨g,h,hg,hh,hgd,hhd,he⟩ := ih₁
  obtain ⟨g',h',hg',hh',hgd',hhd',he'⟩ := ih₂
  refine ⟨g*g',h*h',localGL_mul v hg hg',localGL_mul v hh hh',?_,?_,?_⟩
  · rw [det_mul,hgd,hgd',one_mul]
  · rw [det_mul,hhd,hhd',one_mul]
  · rw [←quadricVectorTransform_mul,he,he']


/-- A finite chain of integral chart moves is an actual integral
SL(2) x SL(4) orbit equivalence in the local field. -/
theorem quadricChartEquiv_integralSLOrbit {a b : Fin 20→LocalIntegers v}
    (he : Relation.EqvGen quadricChartStep a b) : quadricIntegralSLOrbit v a b := by
  induction he with
  | rel a b hr => exact quadricChartStep_integralSLOrbit v hr
  | refl a => exact quadricIntegralSLOrbit_refl v a
  | symm a b _ ih => exact quadricIntegralSLOrbit_symm v ih
  | trans a b c _ _ ih₁ ih₂ => exact quadricIntegralSLOrbit_trans v ih₁ ih₂

/-- Uniform count of distinct actual smooth integral SL orbits at
sufficiently large finite primes. -/
theorem quadric_smoothSLOrbit_count :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (24:LocalResidue w)≠0 → (331776:LocalResidue w)≠0 → (191102976:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ {O : Type} [Fintype O] (a : O→Fin 20→LocalIntegers w) (A B : LocalIntegers w),
      (∀ o,quadricDeltaStarInvariantPair.evalA (a o)=A ∧
        quadricDeltaStarInvariantPair.evalB (a o)=B) →
      (∀ o,quadricDeltaStarData.eval (IsLocalRing.residue (LocalIntegers w) ∘ a o)=0 ∧
        ¬quadricDeltaStarData.singular (IsLocalRing.residue (LocalIntegers w) ∘ a o)) →
      (∀ o o',o≠o'→¬quadricIntegralSLOrbit w (a o) (a o')) →
      Fintype.card O≤C := by
  obtain ⟨C,N,h⟩ := quadric_smoothIntegralOrbit_count (K:=K)
  refine ⟨C,N,?_⟩
  intro w hu hA hB hq O _ a A B hI hs hd
  exact h w hu hA hB hq a A B hI hs
    (fun o o' hne he=>hd o o' hne (quadricChartEquiv_integralSLOrbit w he))

end SelmerRank
