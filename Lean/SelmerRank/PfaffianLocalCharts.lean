import SelmerRank.PfaffianIntegralLift

/-! Finite congruence cells of the actual level-five compact subgroup.
The integral chart identifies each cell with an additive residue ball
of the same Haar mass. This applies at primes above five as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
set_option Elab.async false
noncomputable section
open NumberField Matrix MeasureTheory Set
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.PfaffianLocalCharts
open PfaffianIntegralLift PfaffianIntegralGroup

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "r" => IsLocalRing.residue (LocalIntegers v)

abbrev Residue (n : ℕ) := Fin 48 → O ⧸ localResidueIdeal v n
def residues (n : ℕ) : Set (Residue v n) := localVectorResidue v 48 n '' domain v
abbrev Cell (n : ℕ) := Index v × residues v n

instance finiteResidues (n : ℕ) : Finite (residues v n) := by
  let := localResidueQuotient_finite v n
  infer_instance

def ball (n : ℕ) (a : residues v n) : Set (Fin 48 → O) :=
  localVectorResidue v 48 n ⁻¹' {a.val}

def ballImage (n : ℕ) (a : residues v n) : Set (Fin 48 → F) := castVec v '' ball v n a

theorem ball_subset (n : ℕ) (hn : 1 ≤ n) (a : residues v n) : ball v n a ⊆ domain v := by
  obtain ⟨_,z,hz,rfl⟩ := a
  intro x hx
  change localVectorResidue v 48 n x = localVectorResidue v 48 n z at hx
  have he : localVectorResidueField v 48 x = localVectorResidueField v 48 z := by
    funext i
    change r (x i) = r (z i)
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
    exact localResidueIdeal_mono v hn (Ideal.Quotient.eq.mp (congrFun hx i))
  rwa [domain,Set.mem_preimage,he]

theorem ball_clopen (n : ℕ) (a : residues v n) : IsClopen (ball v n a) := by
  have hl : IsLocallyConstant (localVectorResidue v 48 n) := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro b
    have he : localVectorResidue v 48 n ⁻¹' {b} = Set.pi univ
        (fun i => Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {b i}) := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
      exact funext_iff
    rw [he]
    exact isOpen_set_pi finite_univ (fun i _ => localResidue_fiber_open v n (b i))
  exact hl.isClopen_fiber a.val

theorem ballImage_open (n : ℕ) (a : residues v n) : IsOpen (ballImage v n a) :=
  (castVec_openEmbedding v).isOpenMap _ (ball_clopen v n a).isOpen

theorem ballImage_compact (n : ℕ) (a : residues v n) : IsCompact (ballImage v n a) :=
  (ball_clopen v n a).isClosed.isCompact.image (castVec_openEmbedding v).continuous

theorem ballImage_subset (n : ℕ) (hn : 1 ≤ n) (a : residues v n) : ballImage v n a ⊆ D v :=
  Set.image_mono (ball_subset v n hn a)

theorem ballImage_mass (n : ℕ) (a : residues v n) :
    localFieldVectorHaar v 48 (ballImage v n a) = ENNReal.ofReal (1/primeNorm v^(n*48)) := by
  have he : localFieldVectorHaar v 48 (ballImage v n a) = localVectorHaar v 48 (ball v n a) :=
    localFieldVectorHaar_image v 48 (ball v n a) (ball_clopen v n a).isClosed.isCompact
  rw [he,←localVectorResidue_fiber_mass v 48 n a.val,Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl


theorem ballImage_partition (n : ℕ) (hn : 1 ≤ n) :
    (⋃ a : residues v n, ballImage v n a) = D v ∧
      Pairwise (Function.onFun Disjoint (ballImage v n)) := by
  constructor
  · apply Set.Subset.antisymm (Set.iUnion_subset (ballImage_subset v n hn))
    rintro _ ⟨t,ht,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,t,ht,rfl⟩,t,rfl,rfl⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy := (castVec_openEmbedding v).injective he
    subst y
    exact hab (Subtype.ext ((Eq.symm hx).trans hy))

theorem cell_volume (n : ℕ) (hn : 1 ≤ n) :
    (∑' c : Cell v n, localFieldVectorHaar v 48 (ballImage v n c.2)) =
      ENNReal.ofReal (representationGoodFactor (primeNorm v) 5) := by
  obtain ⟨hu,hp⟩ := ballImage_partition v n hn
  rw [←D_volume_sum,←hu,measure_iUnion hp (fun a => (ballImage_open v n a).measurableSet),
    ENNReal.tsum_prod']
  let : Fintype (Index v) := Fintype.ofFinite _
  change (∑' _ : Index v, ∑' a : residues v n, localFieldVectorHaar v 48 (ballImage v n a)) = _
  rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]

def code (n : ℕ) (u : U v) : Cell v n :=
  let z := (chartEquiv v).symm u
  (z.1,⟨_,z.2.val,z.2.property,rfl⟩)

theorem code_chartMap (n : ℕ) (a : Index v) (t : domain v) :
    code v n (chartMap v (a,t)) = (a,⟨_,t.val,t.property,rfl⟩) := by
  change code v n (chartEquiv v (a,t)) = _
  have he := (chartEquiv v).symm_apply_apply (a,t)
  have h1 := congrArg (fun z : Index v × domain v => z.1) he
  have h2 := congrArg (fun z : Index v × domain v => localVectorResidue v 48 n z.2.val) he
  exact Prod.ext h1 (Subtype.ext h2)

def piece (n : ℕ) (c : Cell v n) : Set (U v) := code v n ⁻¹' {c}

theorem piece_iff (n : ℕ) (c : Cell v n) (a : Index v) (t : domain v) :
    chartMap v (a,t) ∈ piece v n c ↔ a = c.1 ∧ t.val ∈ ball v n c.2 := by
  rw [piece,mem_preimage,mem_singleton_iff,code_chartMap,Prod.ext_iff,Subtype.ext_iff]
  rfl


theorem piece_compact (n : ℕ) (c : Cell v n) : IsCompact (piece v n c) := by
  let T : Set (domain v) := Subtype.val ⁻¹' ball v n c.2
  have he : piece v n c = (fun t : domain v => chartMap v (c.1,t)) '' T := by
    ext u
    obtain ⟨⟨a,t⟩,rfl⟩ := (chartMap_bijective v).2 u
    rw [piece_iff]
    constructor
    · rintro ⟨ha,h⟩
      subst a
      exact ⟨t,h,rfl⟩
    · rintro ⟨s,hs,he⟩
      have he' := (chartMap_bijective v).1 he
      obtain ⟨ha,ht⟩ := Prod.mk.inj he'
      exact ⟨ha.symm,ht ▸ hs⟩
  let : CompactSpace (domain v) := isCompact_iff_compactSpace.mp (domain_clopen v).isClosed.isCompact
  rw [he]
  exact ((ball_clopen v n c.2).isClosed.preimage continuous_subtype_val).isCompact.image
    (chartMap_continuous v c.1)

theorem piece_clopen (n : ℕ) (c : Cell v n) : IsClopen (piece v n c) := by
  refine ⟨(piece_compact v n c).isClosed,isClosed_compl_iff.mp ?_⟩
  have he : (piece v n c)ᶜ = ⋃ a ∈ ({c}ᶜ : Set (Cell v n)), piece v n a := by
    ext u
    simp [piece]
  rw [he]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) (fun a _ => (piece_compact v n a).isClosed)

def reduction (n : ℕ) : U v →* Index v × PfaffianIntegralGroup.Quot (O ⧸ localResidueIdeal v n) :=
  ((reduce r).prod (reduce (Ideal.Quotient.mk (localResidueIdeal v n)))).comp
    (integral v).symm.toMonoidHom

theorem reduction_chart (n : ℕ) (a : Index v) (t : domain v) :
    reduction v n (chartMap v (a,t)) =
      (a,reduce (Ideal.Quotient.mk (localResidueIdeal v n)) (coords v a t)) := by
  change (reduce r ((integral v).symm (integral v (coords v a t))),
    reduce (Ideal.Quotient.mk (localResidueIdeal v n)) ((integral v).symm (integral v (coords v a t)))) = _
  rw [MulEquiv.symm_apply_apply,reduce_coords]

theorem reduction_eq_iff (n : ℕ) (u w : U v) :
    reduction v n u = reduction v n w ↔ code v n u = code v n w := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (chartMap_bijective v).2 u
  obtain ⟨⟨b,y⟩,rfl⟩ := (chartMap_bijective v).2 w
  rw [code_chartMap,code_chartMap,reduction_chart,reduction_chart,Prod.ext_iff,Prod.ext_iff,
    Subtype.ext_iff]
  dsimp only
  refine and_congr_right fun hab => ?_
  subst b
  rw [coords,coords,map_mul,map_mul,mul_right_inj,PfaffianIntegralChart.reduce_eq]
  rfl

theorem code_mul_left (n : ℕ) (g u w : U v) :
    code v n (g*u) = code v n (g*w) ↔ code v n u = code v n w := by
  rw [←reduction_eq_iff,←reduction_eq_iff,map_mul,map_mul,mul_right_inj]

theorem code_mul_right (n : ℕ) (g u w : U v) :
    code v n (u*g) = code v n (w*g) ↔ code v n u = code v n w := by
  rw [←reduction_eq_iff,←reduction_eq_iff,map_mul,map_mul,mul_left_inj]

theorem code_surjective (n : ℕ) : Function.Surjective (code v n) := by
  rintro ⟨a,_,x,hx,rfl⟩
  exact ⟨_,code_chartMap v n a ⟨x,hx⟩⟩

theorem piece_translate (n : ℕ) (c d : Cell v n) :
    ∃ g : U v, (fun u => g*u) ⁻¹' piece v n d = piece v n c := by
  obtain ⟨x,rfl⟩ := code_surjective v n c
  obtain ⟨y,rfl⟩ := code_surjective v n d
  refine ⟨y*x⁻¹,?_⟩
  ext u
  have h := code_mul_left v n (y*x⁻¹) u x
  rw [inv_mul_cancel_right] at h
  exact h

theorem piece_partition (n : ℕ) :
    (⋃ c : Cell v n, piece v n c) = Set.univ ∧ Pairwise (Function.onFun Disjoint (piece v n)) := by
  constructor
  · exact Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨code v n u,rfl⟩
  · intro c d hcd
    exact Set.disjoint_left.mpr fun _ hc hd => hcd ((Eq.symm hc).trans hd)

/-- The additive coordinate volumes agree with every left-invariant
measure on U with the indicated normalization, at every positive depth. -/
theorem piece_mass [MeasurableSpace (U v)] [BorelSpace (U v)]
    (μ : Measure (U v)) [μ.IsMulLeftInvariant]
    (hm : μ univ = ENNReal.ofReal (representationGoodFactor (primeNorm v) 5))
    (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) :
    μ (piece v n c) = localFieldVectorHaar v 48 (ballImage v n c.2) := by
  obtain ⟨hu,hp⟩ := piece_partition v n
  have he (d : Cell v n) : μ (piece v n d) = μ (piece v n c) := by
    obtain ⟨g,hg⟩ := piece_translate v n c d
    exact (measure_preimage_mul μ g _).symm.trans (congrArg μ hg)
  have hb (d : Cell v n) : localFieldVectorHaar v 48 (ballImage v n d.2) =
      localFieldVectorHaar v 48 (ballImage v n c.2) := by rw [ballImage_mass,ballImage_mass]
  let : Fintype (Cell v n) := Fintype.ofFinite _
  let : Nonempty (Cell v n) := ⟨c⟩
  rw [←hu,measure_iUnion hp (fun d => (piece_clopen v n d).isOpen.measurableSet),
    ←cell_volume v n hn] at hm
  have he' := funext he
  have hb' := funext hb
  rw [he',hb',tsum_fintype,tsum_fintype,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Finset.card_univ] at hm
  exact (ENNReal.mul_right_inj (by positivity) (by finiteness)).mp hm


end SelmerRank.PfaffianLocalCharts
