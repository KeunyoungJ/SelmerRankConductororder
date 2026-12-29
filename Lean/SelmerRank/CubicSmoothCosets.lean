import SelmerRank.CubicSmoothSLOrbits
import SelmerRank.CubicInvariantTransform

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F]

theorem cubic_sameArrival_stabilizer (f : TernaryCubic F)
    (g g' : Matrix (Fin 3) (Fin 3) F) (hg : g.det≠0) (hg' : g'.det≠0)
    (he : f.transform g=f.transform g') :
    ∃ s : Matrix (Fin 3) (Fin 3) F,s.det≠0 ∧ f.transform s=f ∧ g=s*g' := by
  have hu : IsUnit g'.det := isUnit_iff_ne_zero.mpr hg'
  have hdet := Matrix.det_nonsing_inv_mul_det _ hu
  have hinv : g'⁻¹.det≠0 := fun hz=>by rw [hz,zero_mul] at hdet; exact zero_ne_one hdet
  refine ⟨g*g'⁻¹,by rw [det_mul]; exact mul_ne_zero hg hinv,?_,?_⟩
  · rw [←TernaryCubic.transform_mul,he,TernaryCubic.transform_mul,
      Matrix.mul_nonsing_inv _ hu,TernaryCubic.transform_one]
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ hu).symm

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def smoothAdmissibleCubicCosets (f : TernaryCubic (LocalField v)) :
    Set (LocalProjectiveMatrixCoset v 3) :=
  {q | ∃ (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (b : Fin 10→LocalIntegers v),
    g.det≠0 ∧ f.transform g=TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ b) ∧
      ternaryCubicDeltaStarData.eval (IsLocalRing.residue (LocalIntegers v) ∘ b)=0 ∧
      ¬ternaryCubicDeltaStarData.singular (IsLocalRing.residue (LocalIntegers v) ∘ b) ∧
      Quotient.mk (localProjectiveMatrixSetoid v 3) g=q}

theorem smoothAdmissibleCubicCosets_subset (f : TernaryCubic (LocalField v)) :
    smoothAdmissibleCubicCosets v f⊆admissibleCubicCosets v f := by
  rintro q ⟨g,b,hg,he,_,_,hq⟩
  refine ⟨g,hg,?_,hq⟩
  rw [he]
  intro i
  rw [TernaryCubic.coordinates_ofCoordinates]
  exact (b i).property

/-- Uniform actual smooth cubic coset count with an explicit finite
projective stabilizer list. Every other input here is already used
for the full cubic admissible set. -/
theorem smoothAdmissibleCubicCosets_card (v₀ : FinitePrime K)
    (hInv : ∀ v : FinitePrime K,FisherCubicDiscriminantInvariant v) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (2:LocalResidue w)≠0→(3:LocalResidue w)≠0→(1296:LocalResidue w)≠0→(46656:LocalResidue w)≠0→
      N<Nat.card (LocalResidue w) →
      ∀ (f : TernaryCubic (LocalField w)),f.IsLocalIntegral w→f.discriminant w≠0→
      ∀ {S : Type} [Fintype S] (G : S→Matrix (Fin 3) (Fin 3) (LocalField w)),
      (∀ s,s.det≠0→f.transform s=f→∃ i : S,∃ z : LocalField w,z≠0 ∧ s=z • G i) →
      Finite (smoothAdmissibleCubicCosets w f) ∧
        Nat.card (smoothAdmissibleCubicCosets w f)≤C*Fintype.card S := by
  obtain ⟨C,N,hCN⟩ := cubic_smoothSLOrbit_count v₀ (hInv v₀)
  refine ⟨C,N,?_⟩
  intro w h₂ h₃ hA hB hq f hf hd S _ G hstab
  let O := smoothAdmissibleCubicCosets w f
  let : Finite (admissibleCubicCosets w f) := (admissibleCubicCosets_bound w (hInv w) f hf hd).1
  let : Finite O := Finite.of_injective
    (fun p : O=>(⟨p.val,smoothAdmissibleCubicCosets_subset w f p.property⟩ : admissibleCubicCosets w f))
    (fun _ _ he=>Subtype.ext (congrArg (fun p : admissibleCubicCosets w f=>p.val) he))
  let : Fintype O := Fintype.ofFinite _
  choose g b hg he hz hs hp using fun p : O=>p.property
  let φ := (LocalIntegers w).subtype
  let a := f.localIntegralCoeffs w hf
  let I := ternaryCubicExplicitInvariantPair
  have ha : φ ∘ a=f.coordinates := rfl
  have hI (o : O) : I.evalA (b o)=I.evalA a ∧ I.evalB (b o)=I.evalB a := by
    have hi := ternaryCubicTransform_invariants v₀ (hInv v₀) f (g o) (hg o)
    rw [he o,TernaryCubic.coordinates_ofCoordinates,←ha] at hi
    constructor
    · apply Subtype.ext
      change φ (I.evalA (b o))=φ (I.evalA a)
      rw [I.evalA_map,I.evalA_map]
      exact hi.1
    · apply Subtype.ext
      change φ (I.evalB (b o))=φ (I.evalB a)
      rw [I.evalB_map,I.evalB_map]
      exact hi.2
  let R : Setoid O := {
    r := fun o o'=>cubicIntegralSLOrbit w (b o) (b o')
    iseqv := ⟨fun o=>cubicIntegralSLOrbit_refl w _,
      fun hr=>cubicIntegralSLOrbit_symm w hr,fun hr ht=>cubicIntegralSLOrbit_trans w hr ht⟩ }
  let Q := Quotient R
  let : Fintype Q := Fintype.ofFinite _
  let q : O→Q := Quotient.mk R
  let r : Q→O := Quotient.out
  have hr (c : Q) : q (r c)=c := Quotient.out_eq c
  have hcard : Fintype.card Q≤C := by
    apply hCN w h₂ h₃ hA hB hq (fun c=>b (r c)) (I.evalA a) (I.evalB a) (fun c=>hI (r c))
      (fun c=>⟨hz (r c),hs (r c)⟩)
    intro c c' hne hrel
    apply hne
    rw [←hr c,←hr c']
    exact Quotient.sound hrel
  have hrel (o : O) : cubicIntegralSLOrbit w (b (r (q o))) (b o) :=
    Quotient.exact (hr (q o))
  choose U hU hdU hUU using hrel
  let g₀ (o : O) := g (r (q o))*U o
  have hd₀ (o : O) : (g₀ o).det≠0 := by
    dsimp [g₀]
    rw [det_mul,hdU,mul_one]
    exact hg _
  have he₀ (o : O) : f.transform (g₀ o)=f.transform (g o) := by
    dsimp [g₀]
    rw [←TernaryCubic.transform_mul,he,he]
    have h := hUU o
    rw [cubicActionMatrix_det_one_transform _ _ (hdU o)] at h
    have h' := congrArg TernaryCubic.ofCoordinates h
    rw [TernaryCubic.ofCoordinates_coordinates] at h'
    exact h'
  choose s hds hst hsg using fun o=>cubic_sameArrival_stabilizer f (g o) (g₀ o) (hg o) (hd₀ o) (he₀ o).symm
  choose i z hz' hsi using fun o=>hstab (s o) (hds o) (hst o)
  let code (o : O) : Q×S := (q o,i o)
  have hgcos (o : O) : Quotient.mk (localProjectiveMatrixSetoid w 3) (G (i o)*g (r (q o)))=o.val := by
    rw [←hp o]
    apply Quotient.sound
    refine ⟨z o,hz' o,U o,hU o,?_⟩
    rw [hsg o,hsi o]
    dsimp [g₀]
    rw [Matrix.smul_mul,Matrix.mul_assoc]
  have hinj : Function.Injective code := by
    intro o o' hcode
    have hq' : q o=q o' := congrArg Prod.fst hcode
    have hi' : i o=i o' := congrArg Prod.snd hcode
    apply Subtype.ext
    rw [←hgcos o,←hgcos o',hq',hi']
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective code hinj).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ hcard)

end SelmerRank
