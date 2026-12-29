import SelmerRank.CubicLocalSlice
import SelmerRank.CubicLocalCharts
import SelmerRank.CubicLocalCalibration
import SelmerRank.AdmissibleArrivalMultiplicity
import SelmerRank.WeightedCompactFiberCover
import SelmerRank.QuarticLocalHaarPatch

/-!
For every integral soluble slice, all residue cells of the integral projective
group are injective chart domains once the depth is at least v(3)+1.
The image of each cell in coefficient space is exactly its group action.
The compact coefficient space lets us compare all fibers near one invariant
pair using the multiplicity on the central fiber and the local constancy of
weights. Summing gives the finite-place cubic pushforward of lem:pushforward,
with the original content restriction and no exclusion at primes over 2 or 3.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false
noncomputable section
open MeasureTheory NumberField Matrix Set Filter MulOpposite
open scoped Classical NumberField MatrixGroups Topology ENNReal BigOperators

namespace SelmerRank.CubicLocalCellMass

open CubicLocalSlice CubicArchVolume CubicLocalCharts TernaryCubic

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}

structure Patch (v : FinitePrime K) (m : Slice (LocalField v)) (G : Mat (LocalField v))
    (S : Set (Fin 2 → LocalField v)) (d : ℝ) : Prop where
  detG : G.det ≠ 0
  openS : IsOpen S
  compactS : IsCompact S
  pos : 0 < d
  jacS : ∀ s ∈ S, ‖m.jac s‖ = d
  injS : InjOn m.parameters S
  disc : ∀ s ∈ S, ((m.family s).transform G).discriminant v ≠ 0
  integral : ∀ s ∈ S, ((m.family s).transform G).IsLocalIntegral v

def cellRegion (v : FinitePrime K) (m : Slice (LocalField v)) (G : Mat (LocalField v))
    (S : Set (Fin 2 → LocalField v)) (n : ℕ) (c : Cell v n) :=
  integralImage v m G (H v c.1).val (B v n c.2) S

variable {m : Slice (LocalField v)} {G : Mat (LocalField v)} {S : Set (Fin 2 → (LocalField v))} {d : ℝ} {n : ℕ}

namespace Patch

variable (h : Patch v m G S d)

theorem region_iff (hn : 1 ≤ n) (c : Cell v n) (x : Fin 10 → LocalIntegers v) :
    x ∈ cellRegion v m G S n c ↔
      ∃ s ∈ S, ∃ u ∈ piece v n c, u.val • ((m.family s).transform G) = cubicLocalVectorModel v x := by
  have hh (s : Fin 2 → (LocalField v)) : (∃ u ∈ piece v n c,
      u.val • ((m.family s).transform G) = cubicLocalVectorModel v x) ↔
      ∃ t ∈ B v n c.2, ((m.family s).transform G).transform (mat t * (H v c.1).val) =
        cubicLocalVectorModel v x := by
    exact (Set.ext_iff.mp (piece_action v n hn c ((m.family s).transform G)) _).symm
  simp_rw [hh]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
    refine ⟨y ∘ Sum.inr,hy.2,y ∘ Sum.inl,hy.1,?_⟩
    apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
    rw [cubicLocalVectorModel,coordinates_ofCoordinates,←m.coordinates G (H v c.1).val y]
    exact he
  · rintro ⟨s,hs,t,ht,he⟩
    refine ⟨_,⟨Sum.elim t s,⟨ht,hs⟩,rfl⟩,?_⟩
    rw [m.coordinates]
    change (((m.family s).transform G).transform (mat t * (H v c.1).val)).coordinates = _
    rw [he,cubicLocalVectorModel,coordinates_ofCoordinates]
    rfl

include h

theorem cell_piece (hI : FisherCubicDiscriminantInvariant v)
    (hn : depth v ≤ n) (c : Cell v n) :
    CubicLocalSlice.Piece v m G (H v c.1).val (B v n c.2) S d := by
  have hu (t : Fin 8 → (LocalField v)) (ht : t ∈ B v n c.2) : ‖(mat t).det‖ = 1 :=
    D_det v t (B_subset v n (one_le_of_depth v hn) c.2 ht)
  refine ⟨h.detG,(H v c.1).det_ne_zero,B_open _ _ _,B_compact _ _ _,h.openS,h.compactS,
    hu,h.pos,h.jacS,h.injS,?_⟩
  intro x hx y hy he
  have hin (z : Axis → (LocalField v)) (hz : z ∈ rectangle (B v n c.2) S) :
      pair (coeffs (m.full G (H v c.1).val z)) = m.parameters (z ∘ Sum.inr) :=
    m.invariants v hI G (H v c.1).val h.detG (H v c.1).det_ne_zero z
      (norm_ne_zero_iff.mp ((hu _ hz.1).trans_ne one_ne_zero))
  have hs : x ∘ Sum.inr = y ∘ Sum.inr :=
    h.injS hx.2 hy.2 (by rw [←hin x hx,←hin y hy,he])
  have ht : x ∘ Sum.inl = y ∘ Sum.inl := by
    apply action_injOn v hI n hn c _ (h.disc _ hx.2) hx.1 hy.1
    apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
    have hco := congrArg coeffs he
    rw [m.coordinates,m.coordinates,←hs] at hco
    exact hco
  funext i
  cases i with
  | inl i => exact congrFun ht i
  | inr i => exact congrFun hs i

theorem cell_integral (hn : 1 ≤ n) (c : Cell v n) :
    ∀ z ∈ m.imageSet G (H v c.1).val (B v n c.2) S, ∀ i, z i ∈ LocalIntegers v := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [m.coordinates]
  let f := (m.family (x ∘ Sum.inr)).transform G
  have he : f.transform (mat (x ∘ Sum.inl) * (H v c.1).val) ∈
      (fun u : localCubicU v => u.val • f) '' piece v n c := by
    rw [←piece_action v n hn c f]
    exact ⟨_,hx.1,rfl⟩
  obtain ⟨u,_,hu⟩ := he
  rw [←hu]
  exact (localCubicU_integral_iff v u.val u.property f).mpr (h.integral _ hx.2)

theorem integral_map (hI : FisherCubicDiscriminantInvariant v)
    (hn : depth v ≤ n) (c : Cell v n) :
    Measure.map (CubicLocalChange.vectorPair v)
      ((localVectorHaar v 10).restrict (cellRegion v m G S n c)) =
      (ENNReal.ofReal ‖(36:(LocalField v))‖ * localFieldVectorHaar v 8 (B v n c.2)) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) :=
  (h.cell_piece hI hn c).integral_map hI (h.cell_integral (one_le_of_depth v hn) c)

theorem weighted_map (hI : FisherCubicDiscriminantInvariant v)
    (hn : depth v ≤ n) (c : Cell v n) (a : IntegralContent K) (w : ℝ)
    (hw : ∀ s ∈ S, ∀ u : localCubicU v, ∀ x : Fin 10 → LocalIntegers v,
      u.val • ((m.family s).transform G) = cubicLocalVectorModel v x →
        cubicVectorPlaceWeight v a x = w) :
    Measure.map (CubicLocalChange.vectorPair v)
      (((localVectorHaar v 10).restrict (cellRegion v m G S n c)).withDensity
        (fun x => ENNReal.ofReal (cubicVectorPlaceWeight v a x))) =
      (ENNReal.ofReal w * ENNReal.ofReal ‖(36:(LocalField v))‖ * localFieldVectorHaar v 8 (B v n c.2)) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  apply (h.cell_piece hI hn c).weighted_map hI (h.cell_integral (one_le_of_depth v hn) c)
  intro x hx
  obtain ⟨s,hs,u,_,he⟩ := (region_iff (one_le_of_depth v hn) c x).mp hx
  exact hw s hs u x he

end Patch

theorem pair_smul (hI : FisherCubicDiscriminantInvariant v) (g : LocalCubicPGL v)
    (f : TernaryCubic (LocalField v)) :
    pair (g • f).coordinates = pair f.coordinates := by
  obtain ⟨P,hP⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [←show op (ProjGenLinGroup.mk P) = g from unop_injective hP,cubicProjective_smul_mk]
  obtain ⟨ha,hb⟩ := ternaryCubicTransform_invariants v hI f P.val P.det_ne_zero
  rw [pair,ha,hb]
  rfl

theorem pair_model_vector (x : Fin 10 → LocalIntegers v) :
    pair (cubicLocalVectorModel v x).coordinates = CubicLocalChange.vectorPair v x := by
  rw [cubicLocalVectorModel,coordinates_ofCoordinates]
  rfl

theorem section_continuous (m : Slice (LocalField v)) (hG : G.det ≠ 0) :
    Continuous (fun s => ((m.family s).transform G).coordinates) := by
  have hb : Continuous (base (R:=LocalField v)) := by
    apply continuous_pi
    intro i
    cases i <;> simp [base] <;> fun_prop
  have hc : Continuous (m.full G 1 ∘ base) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (m.full_derivative G 1 hG (by simp) (base s) (by simp)).choose_spec.1.continuousAt.comp
      hb.continuousAt
  have he : (fun s => ((m.family s).transform G).coordinates) = coeffs ∘ (m.full G 1 ∘ base) := by
    funext s
    rw [Function.comp_apply,Function.comp_apply,m.coordinates]
    change _ = (((m.family s).transform G).transform (mat 0 * 1)).coordinates
    rw [mat_zero,mul_one,transform_one]
  rw [he]
  exact (show Continuous (coeffs (F:=LocalField v)) by unfold coeffs; fun_prop).comp hc

theorem patch_exists (hI : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (hd : f.discriminant v ≠ 0)
    (hi : f.IsLocalIntegral v) :
    ∃ (m : Slice (LocalField v)) (G : Mat (LocalField v)) (S : Set (Fin 2 → LocalField v))
      (d : ℝ) (s : Fin 2 → LocalField v), Patch v m G S d ∧ s ∈ S ∧
        (m.family s).transform G = f ∧ IsOpen (m.parameters '' S) := by
  obtain ⟨a,t,L,hL,hj,he⟩ := Slice.exists_center v hI f hp hd
  let z := fun s => ((a.family s).transform L).coordinates
  have hz : Continuous z := section_continuous a hL
  have hc : Continuous (fun s => ternaryCubicDiscriminant (z s)) := by
    simp_rw [←ternaryCubicDiscriminantPolynomial_eval]
    exact (MvPolynomial.continuous_eval _).comp hz
  have hU : IsOpen {s | ((a.family s).transform L).discriminant v ≠ 0} :=
    isOpen_ne_fun hc continuous_const
  have hV : IsOpen {s | ((a.family s).transform L).IsLocalIntegral v} := by
    have hv : IsOpen (Set.pi Set.univ (fun _ : Fin 10 => (LocalIntegers v : Set (LocalField v)))) :=
      isOpen_set_pi finite_univ (fun _ _ => localRing_isOpen v)
    have h := hv.preimage hz
    change IsOpen {s | ∀ i, ((a.family s).transform L).coordinates i ∈ LocalIntegers v}
    simpa [z,Set.preimage,Set.pi] using h
  obtain ⟨T,hT,ht,ho,hk,hjT,hiT,hpT⟩ := CubicLocalSlice.Piece.section_neighborhood a hj
    ((hU.inter hV).mem_nhds (show t ∈ _ from ⟨by simpa [he] using hd,by simpa [he] using hi⟩))
  exact ⟨a,L,T,‖a.jac t‖,t,⟨hL,ho,hk,norm_pos_iff.mpr hj,hjT,hiT,
    fun _ hs => (hT hs).1,fun _ hs => (hT hs).2⟩,ht,he,hpT⟩

namespace Patch
variable (h : Patch v m G S d)
include h

theorem center_iff (hI : FisherCubicDiscriminantInvariant v)
    (hn : 1 ≤ n) (c : Cell v n) {s : Fin 2 → LocalField v} (hs : s ∈ S)
    (x : Fin 10 → LocalIntegers v) (hx : CubicLocalChange.vectorPair v x = m.parameters s) :
    x ∈ cellRegion v m G S n c ↔
      ∃ u ∈ piece v n c, u.val • ((m.family s).transform G) = cubicLocalVectorModel v x := by
  rw [region_iff hn c x]
  refine ⟨?_,fun hh => ⟨s,hs,hh⟩⟩
  rintro ⟨t,ht,u,hu,he⟩
  have he' : m.parameters t = m.parameters s := by
    rw [←m.pair_family v hI G h.detG t,←pair_smul hI u.val,he,pair_model_vector,hx]
  exact ⟨u,hu,by rwa [←h.injS ht hs he']⟩

theorem clopen (hI : FisherCubicDiscriminantInvariant v)
    (hn : depth v ≤ n) (c : Cell v n) : IsClopen (cellRegion v m G S n c) := by
  let W := B v n c.2
  let J := (H v c.1).val
  let E := rectangle W S
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have hop : IsOpen E := ((B_open v n c.2).prod h.openS).preimage e.continuous
  have hc := h.cell_piece hI hn c
  have ho : IsOpen (m.full G J '' E) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨L,hL,hl⟩ := m.full_derivative G J h.detG hc.detH x (hc.unitD _ hx.1)
    rw [h.jacS _ hx.2] at hl
    have hnL : L.det ≠ 0 := norm_ne_zero_iff.mp (hl.trans_ne
      (mul_pos (norm_pos_iff.mpr (by norm_num)) h.pos).ne')
    obtain ⟨f,hx',hf⟩ := QuarticChartFamily.open_chart_of_det ⟨L,hL,rfl⟩ hnL
    rw [←hf]
    exact ⟨f '' (E ∩ f.source),Set.image_mono inter_subset_left,
      f.isOpen_image_of_subset_source (hop.inter f.open_source) inter_subset_right,⟨x,⟨hx,hx'⟩,rfl⟩⟩
  have ho' : IsOpen (m.imageSet G J W S) := by
    have he : m.imageSet G J W S =
        (fun z : Fin 10 → LocalField v => z ∘ cubicAugmentIndex) ⁻¹' (m.full G J '' E) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa [coeffs,Function.comp_assoc] using hx
      · intro hz
        exact ⟨_,hz,by simp [coeffs,Function.comp_assoc]⟩
    rw [he]
    exact ho.preimage (by fun_prop)
  exact (show IsClopen (m.imageSet G J W S) from ⟨hc.compact_region.isClosed,ho'⟩).preimage
    (show Continuous (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
end Patch

/-- A clopen coefficient region for one admissible coset and one group cell.
Its fiber over the chosen invariant pair consists of precisely the required
translates. The parameter neighborhood can depend on both indices. -/
theorem exists_cell (hI : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (hd : f.discriminant v ≠ 0)
    (q : LocalCubicAdmissible v f) (c : Cell v (depth v)) :
    ∃ (R : Set (Fin 10 → LocalIntegers v)) (V : Set (Fin 2 → LocalField v)),
      IsClopen R ∧ IsOpen V ∧ pair f.coordinates ∈ V ∧
      Measure.map (CubicLocalChange.vectorPair v) ((localVectorHaar v 10).restrict R) =
        (ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 (B v (depth v) c.2)) •
          (localFieldVectorHaar v 2).restrict V ∧
      ∀ x, CubicLocalChange.vectorPair v x = pair f.coordinates →
        (x ∈ R ↔ ∃ u ∈ piece v (depth v) c, u.val • (q.out.val • f) = cubicLocalVectorModel v x) := by
  have hs : (q.out.val • f).HasPoint := by
    obtain ⟨P,hP⟩ := ProjGenLinGroup.mk_surjective q.out.val.unop
    rw [←show op (ProjGenLinGroup.mk P) = q.out.val from unop_injective hP,cubicProjective_smul_mk]
    exact hp.transform _ P.det_ne_zero
  obtain ⟨a,L,T,r,s,h,ht,he,ho⟩ := patch_exists hI (q.out.val • f) hs
    ((cubicProjective_discriminant v hI q.out.val f).trans_ne hd) q.out.property
  have hpair : a.parameters s = pair f.coordinates := by
    rw [←a.pair_family v hI L h.detG s,he,pair_smul hI]
  refine ⟨cellRegion v a L T (depth v) c,a.parameters '' T,h.clopen hI le_rfl c,ho,
    ⟨s,ht,hpair⟩,h.integral_map hI le_rfl c,?_⟩
  intro x hx
  rw [h.center_iff hI (one_le_of_depth v le_rfl) c ht x (hx.trans hpair.symm),he]

abbrev ArrivalIndex (v : FinitePrime K) (f : TernaryCubic (LocalField v)) :=
  LocalCubicAdmissible v f × Cell v (depth v)

open CubicLocalChange

theorem cells (hI : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (hd : f.discriminant v ≠ 0) :
    ∃ (R : ArrivalIndex v f → Set (Fin 10 → LocalIntegers v))
      (V : ArrivalIndex v f → Set (Fin 2 → LocalField v)),
      (∀ i, IsClopen (R i)) ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, pair f.coordinates ∈ V i) ∧
      (∀ i, Measure.map (vectorPair v) ((localVectorHaar v 10).restrict (R i)) =
        (ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 (B v (depth v) i.2.2)) •
          (localFieldVectorHaar v 2).restrict (V i)) ∧
      (∀ x, vectorPair v x = pair f.coordinates →
        (x ∈ ⋃ i, R i ↔ ∃ g : LocalCubicPGL v, g • f = cubicLocalVectorModel v x)) ∧
      (∀ x, vectorPair v x = pair f.coordinates → x ∈ ⋃ i, R i →
        Nat.card {i // x ∈ R i} = Nat.card (MulAction.stabilizer (LocalCubicPGL v) f)) := by
  choose R V hR hV hmem hmap hcenter using fun i : ArrivalIndex v f => exists_cell hI f hp hd i.1 i.2
  let a (t : LocalCubicAdmissible v f × localCubicU v) := t.2.val • (t.1.out.val • f)
  let p (t : LocalCubicAdmissible v f × localCubicU v) : ArrivalIndex v f :=
    (t.1,code v (depth v) t.2)
  have horbit (x) (hx : vectorPair v x = pair f.coordinates) :
      x ∈ ⋃ i, R i ↔ ∃ g : LocalCubicPGL v, g • f = cubicLocalVectorModel v x := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨u,_,hu⟩ := (hcenter i x hx).mp hi
      exact ⟨u.val*i.1.out.val,by rw [mul_smul,hu]⟩
    · rintro ⟨g,hg⟩
      have hi : (g • f).IsLocalIntegral v := hg.symm ▸ cubicLocalVectorModel_integral v x
      let e := admissibleArrivalParamEquiv (localCubicU v) f (fun z => z.IsLocalIntegral v)
        (fun u z => localCubicU_integral_iff v u.val u.property z)
      let t := e.symm ⟨g,hi⟩
      have ht : t.2.val*t.1.out.val = g := congrArg Subtype.val (e.apply_symm_apply ⟨g,hi⟩)
      exact mem_iUnion.mpr ⟨p t,(hcenter _ x hx).mpr ⟨t.2,rfl,
        by change t.2.val • (t.1.out.val • f) = _; rw [←mul_smul,ht,hg]⟩⟩
  refine ⟨R,V,hR,hV,hmem,hmap,horbit,?_⟩
  intro x hx hr
  obtain ⟨g,hg⟩ := (horbit x hx).mp hr
  have hinj (t s) (h : p t = p s) (he : a t = a s) : t = s := by
    have hq : t.1 = s.1 := congrArg (fun i : ArrivalIndex v f => i.1) h
    have hc : code v (depth v) t.2 = code v (depth v) s.2 := congrArg Prod.snd h
    apply Prod.ext hq
    have hn := (cubicProjective_discriminant v hI s.1.out.val f).trans_ne hd
    apply piece_injOn v hI _ le_rfl (code v (depth v) s.2) _ hn hc rfl
    unfold a at he
    rwa [hq] at he
  have herr (i : ArrivalIndex v f) : x ∈ R i ↔ cubicLocalVectorModel v x ∈ a '' (p ⁻¹' {i}) := by
    rw [hcenter i x hx]
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨(i.1,u),show p (i.1,u) = i from Prod.ext rfl hu,he⟩
    · rintro ⟨t,ht,he⟩
      change p t = i at ht
      subst i
      exact ⟨t.2,rfl,he⟩
  refine (Nat.card_congr (Equiv.subtypeEquivRight herr)).trans
    ((Nat.card_congr (arrivalPieceEquiv p a hinj (cubicLocalVectorModel v x)).symm).trans ?_)
  exact arrivalFiber_card (localCubicU v) f (fun y => y.IsLocalIntegral v)
    (fun u y => localCubicU_integral_iff v u.val u.property y) _ (cubicLocalVectorModel_integral v x) g hg

open CubicLocalCalibration

theorem weight_level_open (hI : FisherCubicDiscriminantInvariant v) (a : IntegralContent K) (w : ℝ) :
    IsOpen {x : Fin 10 → LocalIntegers v | ternaryCubicDeltaStarData.eval x ≠ 0 ∧
      cubicVectorPlaceWeight v a x = w} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hw⟩
  let j := 6*(1+localNatOrder v (ternaryCubicDeltaStarData.eval x))
  let S := localVectorResidue v 10 j ⁻¹' {localVectorResidue v 10 j x}
  have hS : S ∈ 𝓝 x := (localVectorResidue_fiber_open v 10 j _).mem_nhds (by simp)
  filter_upwards [hS] with z hz
  have he : localVectorCongruent v x z j := by
    intro i
    exact Ideal.Quotient.eq.mp (congrFun (show localVectorResidue v 10 j z =
      localVectorResidue v 10 j x from hz) i).symm
  obtain ⟨hd,_,hz'⟩ := cubicVectorPlaceWeight_scaled_precision v hI a x z hx j le_rfl he
  exact ⟨hd,hz'.symm.trans hw⟩

theorem vector_continuous (v : FinitePrime K) : Continuous (vectorPair v) :=
  pair_continuous.comp (show Continuous (fun x : Fin 10 → LocalIntegers v =>
    fun i => (x i : LocalField v)) by fun_prop)

def commonFactor (v : FinitePrime K) : ℝ≥0∞ :=
  ENNReal.ofReal ‖(36:LocalField v)‖ *
    (∑' c : Cell v (depth v),localFieldVectorHaar v 8 (B v (depth v) c.2))

theorem cell_factor_sum (f : TernaryCubic (LocalField v))
    [Finite (LocalCubicAdmissible v f)] [Nonempty (LocalCubicAdmissible v f)]
    [Fintype (ArrivalIndex v f)] :
    (∑ i : ArrivalIndex v f, ENNReal.ofReal ((1:ℝ) / Nat.card (LocalCubicAdmissible v f)) *
        (ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 (B v (depth v) i.2.2))) =
      commonFactor v := by
  let : Fintype (LocalCubicAdmissible v f) := Fintype.ofFinite _
  have hn : (0:ℝ) < Nat.card (LocalCubicAdmissible v f) := by exact_mod_cast Nat.card_pos
  rw [←tsum_fintype (L:=.unconditional _),ENNReal.tsum_prod']
  change (∑' _ : LocalCubicAdmissible v f, ∑' c : Cell v (depth v),
    ENNReal.ofReal ((1:ℝ) / Nat.card (LocalCubicAdmissible v f)) *
      (ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 (B v (depth v) c.2))) = _
  rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card,
    ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,one_div,ENNReal.ofReal_inv_of_pos hn,
    ENNReal.ofReal_natCast,←mul_assoc,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (by finiteness),one_mul]
  rfl

theorem cut_map (v : FinitePrime K) (R : Set (Fin 10 → LocalIntegers v))
    (V D : Set (Fin 2 → LocalField v)) (hD : MeasurableSet D) (hDV : D ⊆ V)
    (b : ℝ≥0∞) (hmap : Measure.map (vectorPair v) ((localVectorHaar v 10).restrict R) =
      b • (localFieldVectorHaar v 2).restrict V)
    (hR : MeasurableSet R) (w : (Fin 10 → LocalIntegers v) → ℝ≥0∞) (c : ℝ≥0∞)
    (hw : ∀ x ∈ R, vectorPair v x ∈ D → w x = c) :
    Measure.map (vectorPair v)
      (((localVectorHaar v 10).restrict (R ∩ vectorPair v ⁻¹' D)).withDensity w) =
      (c*b) • (localFieldVectorHaar v 2).restrict D := by
  have hp := vectorPair_measurable v
  have he : w =ᵐ[(localVectorHaar v 10).restrict (R ∩ vectorPair v ⁻¹' D)] (fun _ => c) :=
    (ae_restrict_mem (hR.inter (hD.preimage hp))).mono fun x hx => hw x hx.1 hx.2
  rw [withDensity_congr_ae he,withDensity_const,Measure.map_smul _ hp.aemeasurable,
    inter_comm,←Measure.restrict_restrict (hD.preimage hp),←Measure.restrict_map hp hD,
    hmap,Measure.restrict_smul,Measure.restrict_restrict hD,Set.inter_eq_self_of_subset_left hDV,
    smul_smul]

/-- The common neighborhood is taken only after identifying every hit of
the central fiber. Compactness and local constancy keep both the actual
place weight and the number of cells through a point unchanged. -/
theorem orbit_near (hI : FisherCubicDiscriminantInvariant v) (a : IntegralContent K)
    (f : TernaryCubic (LocalField v)) (hp : f.HasPoint) (hd : f.discriminant v ≠ 0)
    (hb : pair f.coordinates ∈ baseSet v a)
    (hg : ∃ g : LocalCubicPGL v, (g • f).IsLocalIntegral v) :
    ∃ (W : Set (Fin 10 → LocalIntegers v)) (U : Set (Fin 2 → LocalField v)),
      IsClopen W ∧ IsOpen U ∧ pair f.coordinates ∈ U ∧
      (∀ x, vectorPair v x = pair f.coordinates →
        (x ∈ W ↔ ∃ g : LocalCubicPGL v, g • f = cubicLocalVectorModel v x)) ∧
      ∀ D ⊆ U, MeasurableSet D →
        Measure.map (vectorPair v)
          (((localVectorHaar v 10).restrict (W ∩ vectorPair v ⁻¹' D)).withDensity (weight v a)) =
          ((Nat.card (MulAction.stabilizer (LocalCubicPGL v) f):ℝ≥0∞)⁻¹ * commonFactor v) •
            (localFieldVectorHaar v 2).restrict D := by
  obtain ⟨R,V,hR,hV,hmem,hmap,horbit,hcard⟩ := cells hI f hp hd
  let : Finite (LocalCubicAdmissible v f) := admissible_finite v f hI hd
  obtain ⟨g,hg⟩ := hg
  let : Nonempty (LocalCubicAdmissible v f) :=
    ⟨admissibleCosetMk (localCubicU v) f id (fun z => z.IsLocalIntegral v) g hg⟩
  let : Fintype (ArrivalIndex v f) := Fintype.ofFinite _
  let W := ⋃ i, R i
  let π := vectorPair v
  let p := pair f.coordinates
  let m := Nat.card (MulAction.stabilizer (LocalCubicPGL v) f)
  let w : ℝ := 1 / Nat.card (LocalCubicAdmissible v f)
  have hW : IsClopen W :=
    ⟨isClosed_iUnion_of_finite (fun i => (hR i).isClosed),isOpen_iUnion (fun i => (hR i).isOpen)⟩
  have hm : m ≠ 0 := by
    let x := (g • f).localIntegralCoeffs v hg
    have hex : cubicLocalVectorModel v x = g • f := ofCoordinates_coordinates _
    have hx : π x = p := by
      rw [show π = vectorPair v from rfl,←pair_model_vector,hex,pair_smul hI]
    have hw := (horbit x hx).mpr ⟨g,hex.symm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    let : Nonempty {i // x ∈ R i} := ⟨⟨i,hi⟩⟩
    exact (hcard x hx hw).symm.trans_ne Nat.card_pos.ne'
  let E := {x : Fin 10 → LocalIntegers v | ternaryCubicDeltaStarData.eval x ≠ 0 ∧
      cubicVectorPlaceWeight v a x = w}
  let L := {x | Nat.card {i // x ∈ R i} = m}
  have ho : IsOpen L := (finiteClopenCover_card_locallyConstant R hR).isOpen_fiber m
  have hsub : π ⁻¹' {p} ⊆ Wᶜ ∪ (E ∩ L) := by
    intro x hx
    change π x = p at hx
    by_cases h : x ∈ W
    · obtain ⟨u,hu⟩ := (horbit x hx).mp h
      have hbx : vectorPair v x ∈ baseSet v a := by change π x ∈ _; rw [hx]; exact hb
      exact Or.inr ⟨⟨((vector_base_iff v a x).mp hbx).1,
        weight_eq_of_orbit v a x hbx f hp u hu.symm⟩, hcard x hx h⟩
    · exact Or.inl h
  obtain ⟨T,hTo,hTp,hT⟩ := compactFiber_open_cover π (vector_continuous v) p _
    (hW.isClosed.isOpen_compl.union ((weight_level_open hI a w).inter ho)) hsub
  refine ⟨W,T ∩ ⋂ i,V i,hW,hTo.inter (isOpen_iInter_of_finite hV),⟨hTp,mem_iInter.mpr hmem⟩,
    horbit,?_⟩
  intro D hDU hD
  have hgood (x) (hx : x ∈ W) (hxD : π x ∈ D) : x ∈ E ∩ L :=
    (hT (show x ∈ π ⁻¹' T from (hDU hxD).1)).resolve_left (fun h => h hx)
  let A := fun i => R i ∩ π ⁻¹' D
  let b := fun i : ArrivalIndex v f => ENNReal.ofReal ‖(36:LocalField v)‖ *
      localFieldVectorHaar v 8 (B v (depth v) i.2.2)
  have hπ := vectorPair_measurable v
  have hv (i) : Measure.map π (((localVectorHaar v 10).restrict (A i)).withDensity (weight v a)) =
      (ENNReal.ofReal w*b i) • (localFieldVectorHaar v 2).restrict D := by
    apply cut_map v (R i) (V i) D hD (fun _ hy => mem_iInter.mp (hDU hy).2 i)
      (b i) (hmap i) (hR i).isOpen.measurableSet
    intro x hx hxD
    exact congrArg ENNReal.ofReal (hgood x (mem_iUnion.mpr ⟨i,hx⟩) hxD).1.2
  have hn (x) (hx : x ∈ W ∩ π ⁻¹' D) : Nat.card {i // x ∈ A i} = m := by
    have he (i) : x ∈ A i ↔ x ∈ R i := ⟨fun h => h.1,fun h => ⟨h,hx.2⟩⟩
    exact (Nat.card_congr (Equiv.subtypeEquivRight he)).trans (hgood x hx.1 hx.2).2
  have hh := finiteCover_map_withDensity (localVectorHaar v 10) (localFieldVectorHaar v 2)
    π hπ (weight v a) A (W ∩ π ⁻¹' D) D
    (fun i => (hR i).isOpen.measurableSet.inter (hD.preimage hπ))
    (hW.isOpen.measurableSet.inter (hD.preimage hπ))
    (fun i _ hx => ⟨mem_iUnion.mpr ⟨i,hx.1⟩,hx.2⟩) m hm hn (fun i => ENNReal.ofReal w*b i) hv
  have hf : (∑ i, ENNReal.ofReal w*b i) = commonFactor v := cell_factor_sum f
  rw [hf] at hh
  exact hh

open CubicKummer WeierstrassCurve

theorem short_pair (z : Fin 10 → LocalField v) :
    ternaryCubic_c4 z = -48 * pair z 0 ∧ ternaryCubic_c6 z = -864 * pair z 1 := by
  obtain ⟨ha,hb⟩ := ternaryCubicExplicitInvariant_eval z
  rw [pair,ha,hb]
  constructor <;> simp <;> field_simp <;> ring

theorem soluble_pair (W : WeierstrassCurve (LocalField v)) (u : SolubleFiber W) :
    pair u.val.coordinates = ![W.a₄,W.a₆] := by
  obtain ⟨ha,hb⟩ := short_pair u.val.coordinates
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (by norm_num : (-48:LocalField v) ≠ 0) (ha.symm.trans u.property.1)
  · exact mul_left_cancel₀ (by norm_num : (-864:LocalField v) ≠ 0) (hb.symm.trans u.property.2.1)

theorem orbit_of_weight (W : WeierstrassCurve (LocalField v)) (a : IntegralContent K)
    (x : Fin 10 → LocalIntegers v) (hx : vectorPair v x = ![W.a₄,W.a₆])
    (hw : cubicVectorPlaceWeight v a x ≠ 0) :
    ∃ o : SolubleOrbit W, ∃ g : LocalCubicPGL v, g • o.out.val = cubicLocalVectorModel v x := by
  have hp : (cubicLocalVectorModel v x).HasPoint := by
    by_contra h
    exact hw (by simp [cubicVectorPlaceWeight,h])
  obtain ⟨ha,hb⟩ := short_pair (cubicLocalVectorModel v x).coordinates
  rw [pair_model_vector,hx] at ha hb
  let u : SolubleFiber W := ⟨cubicLocalVectorModel v x,ha,hb,hp⟩
  let o : SolubleOrbit W := Quotient.mk _ u
  exact ⟨o,Quotient.exact (show Quotient.mk _ u = Quotient.mk _ o.out from (Quotient.out_eq o).symm)⟩

theorem orbit_ext (W : WeierstrassCurve (LocalField v)) (o u : SolubleOrbit W)
    (g h : LocalCubicPGL v) (he : g • o.out.val = h • u.out.val) : o = u := by
  refine (Quotient.out_eq o).symm.trans ((Quotient.sound ?_).trans (Quotient.out_eq u))
  exact ⟨g⁻¹*h,by change (g⁻¹*h) • u.out.val = o.out.val; rw [mul_smul,←he,inv_smul_smul]⟩

theorem patch_of_curve (hI : FisherCubicDiscriminantInvariant v) (hM : MattuckInput K)
    (a : IntegralContent K) (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic]
    (hp : (![W.a₄,W.a₆] : Fin 2 → LocalField v) ∈ baseSet v a) :
    ∃ D : Set (Fin 2 → LocalField v), IsOpen D ∧ ![W.a₄,W.a₆] ∈ D ∧ D ⊆ baseSet v a ∧
      Measure.map (vectorPair v)
        (((localVectorHaar v 10).restrict (vectorPair v ⁻¹' D)).withDensity (weight v a)) =
        ENNReal.ofReal (CubicLocalCalibration.factor v) • (localFieldVectorHaar v 2).restrict D := by
  let p : Fin 2 → LocalField v := ![W.a₄,W.a₆]
  let π := vectorPair v
  let μ := localVectorHaar v 10
  let ν := localFieldVectorHaar v 2
  let w := weight v a
  let : Finite (SolubleOrbit W) := (solubleOrbit_mass_finitePlace v hI hM W).1
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  obtain ⟨hA,hB⟩ := quarticLocalPairDepth_integral v hp.1.1
  have hr (o : SolubleOrbit W) : pair o.out.val.coordinates = p := soluble_pair W o.out
  choose C T hTc hTo hTp hcenter hT using fun o : SolubleOrbit W =>
    orbit_near hI a o.out.val o.out.property.2.2 (soluble_discriminant v W o.out)
      (by rw [hr o]; exact hp) (soluble_arrival v W hI hA hB o.out)
  let Z : Set (Fin 10 → LocalIntegers v) :=
    {x | ternaryCubicDeltaStarData.eval x ≠ 0 ∧ cubicVectorPlaceWeight v a x = 0}
  have hπ : Continuous π := vector_continuous v
  have hcov (x : Fin 10 → LocalIntegers v) (hx : π x=p) : x ∈ Z ∨ ∃ o,x ∈ C o := by
    by_cases hw : cubicVectorPlaceWeight v a x = 0
    · exact Or.inl ⟨((vector_base_iff v a x).mp (by change π x ∈ _; rw [hx]; exact hp)).1,hw⟩
    obtain ⟨o,ho⟩ := orbit_of_weight W a x hx hw
    exact Or.inr ⟨o,(hcenter o x (hx.trans (hr o).symm)).mpr ho⟩
  have hdis (o u : SolubleOrbit W) (hne : o ≠ u) (x : Fin 10 → LocalIntegers v)
      (hx : π x=p) (ho : x ∈ C o) (hu : x ∈ C u) : False := by
    obtain ⟨g,hg⟩ := (hcenter o x (hx.trans (hr o).symm)).mp ho
    obtain ⟨t,ht⟩ := (hcenter u x (hx.trans (hr u).symm)).mp hu
    exact hne (orbit_ext W o u g t (hg.trans ht.symm))
  obtain ⟨U,hUo,hUp,hU,hUd⟩ := compactFiber_disjoint_cover π hπ p C hTc Z
    (weight_level_open hI a 0) hcov hdis
  let D := (U ∩ baseSet v a) ∩ ⋂ o,T o
  have hDo : IsOpen D := (hUo.inter (quarticLocalInvariantBase_isOpen v _)).inter
    (isOpen_iInter_of_finite hTo)
  have hDp : p ∈ D := ⟨⟨hUp,hp⟩,mem_iInter.mpr fun o => by rw [←hr o]; exact hTp o⟩
  have hD := hDo.measurableSet
  refine ⟨D,hDo,hDp,fun _ hx => hx.1.2,?_⟩
  let E (o : SolubleOrbit W) := C o ∩ π ⁻¹' D
  have hE (o : SolubleOrbit W) : MeasurableSet (E o) :=
    (hTc o).isOpen.measurableSet.inter (hD.preimage hπ.measurable)
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro o u hne
    have hsub (i : SolubleOrbit W) : E i ⊆ C i ∩ π ⁻¹' U :=
      fun _ hx=>⟨hx.1,hx.2.1.1⟩
    exact (hUd hne).mono (hsub o) (hsub u)
  have hwR : (μ.restrict (⋃ o,E o)).withDensity w = (μ.restrict (π ⁻¹' D)).withDensity w := by
    apply withDensity_restrict_eq_of_zero_outside μ w (MeasurableSet.iUnion hE) (hD.preimage hπ.measurable)
    · exact Set.iUnion_subset fun _=>Set.inter_subset_right
    · intro x hx hno
      rcases hU x hx.1.1 with hZ|⟨o,ho⟩
      · exact (congrArg ENNReal.ofReal hZ.2).trans ENNReal.ofReal_zero
      · exact (hno (Set.mem_iUnion.mpr ⟨o,ho,hx⟩)).elim
  let k (o : SolubleOrbit W) : ℝ≥0∞ :=
    (Nat.card (MulAction.stabilizer (LocalCubicPGL v) o.out.val):ℝ≥0∞)⁻¹ * commonFactor v
  have hsum := finiteDisjointCover_map_withDensity μ ν π hπ.measurable w E D hE hEd k
    (fun o => hT o D (fun _ hx => mem_iInter.mp hx.2 o) hD)
  rw [hwR] at hsum
  have hk : (∑ o,k o) = ENNReal.ofReal (CubicLocalCalibration.factor v) := by
    have hf := orbit_chart_factor v hI hM W (depth v) (one_le_of_depth v le_rfl)
    rw [tsum_fintype (β:=SolubleOrbit W)] at hf
    unfold k
    rw [←Finset.sum_mul,mul_comm]
    exact hf
  rw [hk] at hsum
  exact hsum

theorem patches (v : FinitePrime K) (hI : FisherCubicDiscriminantInvariant v)
    (hM : MattuckInput K) (a : IntegralContent K) : Patches v a := by
  intro p hp
  let W := quarticLocalShortCurve v p
  let : W.IsElliptic := quarticLocalShortCurve_elliptic v p hp.2
  have he : (![W.a₄,W.a₆] : Fin 2 → LocalField v) = p := by
    funext i
    fin_cases i <;> rfl
  have h := patch_of_curve hI hM a W (by rw [he]; exact hp)
  rwa [he] at h

/-- The finite-place pushforward, with the original place weight and
the invariant pair normalized by the powers of six. -/
theorem pushforward (v : FinitePrime K) (hI : FisherCubicDiscriminantInvariant v)
    (hM : MattuckInput K) (a : IntegralContent K) :
    Measure.map (vectorPair v) ((localVectorHaar v 10).withDensity (weight v a)) =
      ENNReal.ofReal (CubicLocalCalibration.factor v) •
        (localFieldVectorHaar v 2).restrict (baseSet v a) :=
  map_of_patches v a (patches v hI hM a)

theorem pushforward_cut (v : FinitePrime K) (hI : FisherCubicDiscriminantInvariant v)
    (hM : MattuckInput K) (a : IntegralContent K)
    {D : Set (Fin 2 → LocalField v)} (hD : MeasurableSet D) :
    Measure.map (vectorPair v)
      (((localVectorHaar v 10).restrict (vectorPair v ⁻¹' D)).withDensity (weight v a)) =
      ENNReal.ofReal (CubicLocalCalibration.factor v) •
        (localFieldVectorHaar v 2).restrict (D ∩ baseSet v a) :=
  map_cut_of_patches v a (patches v hI hM a) hD

end SelmerRank.CubicLocalCellMass
