import SelmerRank.HigherWeilWindows
import SelmerRank.WeilExtension

/-! The second rank window, comparison of right selectors and determinant
strip integration for products of two general linear groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5800
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.CubicWeilUnfold
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint SelmerRank.CubicPoint
open SelmerRank.HigherWeilClasses
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilWindows
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar


def quartic (F : Family₂ K) (hF : ∀ q, MeasurableSet (F q)) (hE : exact₂ F) :
    System K 2 (QuarticAdelicClass K × Cl K) where
  tuple := fun p => tuple₂ p.1 p.2
  domain := fun p => D₂ F p.1
  measurable p := D₂_measurable F hF p.1
  regular _ _ h := h.1
  exact_ae I := by
    filter_upwards [generic_ae (K:=K) (1 : Fin 2)] with G hG
    intro _
    obtain ⟨q,c,g,hg⟩ := cover₂ I
    obtain ⟨d,t,ht,hm⟩ := D₂_cover F hE q c _ (hG.right g)
    rw [right_mul] at hm
    refine ⟨((q,d),g*t),⟨hg.mul ht,hm⟩,?_⟩
    rintro ⟨⟨q',d'⟩,b⟩ ⟨hb,hmb⟩
    have h := (hg.mul ht).inv.mul hb
    obtain ⟨eqQ,eqC,eqG⟩ := D₂_unique F hE h hm (by rw [right_mul,mul_inv_cancel_left]; exact hmb)
    exact Prod.ext (Prod.ext eqQ.symm eqC.symm) (inv_mul_eq_one.mp eqG).symm

theorem mass_two (hW : WeilPGL2Input K) :
    ENNReal.ofReal (∏' v : FinitePrime K, specialLinearFactor (primeNorm v) 2) * mass K 2 1 =
      classMass K * scalar K ^ 3 := by
  have hh (q : QuarticAdelicClass K) : ∃ D : Set (QuarticArchGroup K), MeasurableSet D ∧
      ∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ D := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    exact ⟨_,subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU,
      subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep⟩
  choose H hmH huH using hh
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  have hm : mass K 2 1 = (quartic H hmH huH).total 1 :=
    System.compare (canonical K 2) (quartic H hmH huH) 1
  have he : correction K ^ 3 * mass K 2 1 = classMass K * secondMass H / 2 := by
    have h := sum_D₂_window H hmH (by norm_num : (0:ℝ) < 1)
    change correction K ^ 3 * (quartic H hmH huH).total 1 = _ at h
    rw [hm,h]
    unfold classMass secondMass
    simp only [div_eq_mul_inv]
    ac_rfl
  change localFactor K 2 * mass K 2 1 = _
  apply (ENNReal.mul_right_inj (pow_ne_zero 3 (correction_nonzero (K:=K)))
      (ENNReal.pow_ne_top correction_finite)).mp
  rw [mul_left_comm,he,←mul_div_assoc,mul_left_comm,second_eq hW H hmH huH,discScale,mul_pow,
    mul_left_comm (classMass K) 2,mul_comm 2,ENNReal.mul_div_cancel_right (by norm_num)
      (by finiteness)]
  ac_rfl
end SelmerRank.HigherWeilWindows

namespace SelmerRank.WeilExtension
variable {G X : Type} [Group G] [Group X] [MeasurableSpace X] {δ : G →* X}
  {D E W : Set X} (μ : Measure X) [Countable G]

theorem RightDomain.expand (hE : RightDomain δ E)
    (hμ : ∀ g, MeasurePreserving (fun x => x * δ g) μ μ)
    (hD : MeasurableSet D) (hE' : MeasurableSet E) :
    μ D = ∑' g, μ (D ∩ (fun x => x * δ g) ⁻¹' E) := by
  have he : D = ⋃ g, D ∩ (fun x => x * δ g) ⁻¹' E := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun hx => (hE x).exists.imp (fun _ h => ⟨hx,h⟩),fun ⟨_,hx,_⟩ => hx⟩
  refine (congrArg μ he).trans (measure_iUnion ?_ (fun g =>
    hD.inter (hE'.preimage (hμ g).measurable)))
  intro a b hab
  exact Set.disjoint_left.mpr fun x hx hy => hab ((hE x).unique hx.2 hy.2)

theorem RightDomain.compare (hD : RightDomain δ D) (hE : RightDomain δ E)
    (hμ : ∀ g, MeasurePreserving (fun x => x * δ g) μ μ)
    (hD' : MeasurableSet D) (hE' : MeasurableSet E) (hW : MeasurableSet W)
    (hi : ∀ g x, x * δ g ∈ W ↔ x ∈ W) : μ (D ∩ W) = μ (E ∩ W) := by
  rw [hE.expand μ hμ (hD'.inter hW) hE',hD.expand μ hμ (hE'.inter hW) hD']
  refine Eq.trans ?_ ((Equiv.inv G).tsum_eq (fun g =>
    μ ((E ∩ W) ∩ (fun x => x * δ g) ⁻¹' D)))
  refine tsum_congr fun g => ?_
  have hm := (hE'.inter hW).inter (hD'.preimage (hμ g⁻¹).measurable)
  change _ = μ ((E ∩ W) ∩ (fun x => x * δ g⁻¹) ⁻¹' D)
  rw [←(hμ g).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_inter_iff,mem_preimage,hi,map_inv,mul_inv_cancel_right]
  tauto

omit [MeasurableSpace X] [Countable G] in
theorem RightDomain.prod {H Y : Type} [Group H] [Group Y] {η : H →* Y} {U : Set Y}
    (hD : RightDomain δ D) (hU : RightDomain η U) :
    RightDomain (δ.prodMap η) (D ×ˢ U) := by
  rintro ⟨x,y⟩
  obtain ⟨g,hg,hu⟩ := hD x
  obtain ⟨k,hk,hv⟩ := hU y
  exact ⟨(g,k),⟨hg,hk⟩,fun b hb => Prod.ext (hu _ hb.1) (hv _ hb.2)⟩

end SelmerRank.WeilExtension

namespace SelmerRank.HigherWeilPair
open WeilExtension
variable {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

def strip (D : Set X) (f : X → ℝ) (n : ℕ) (a : ℝ) :=
  D ∩ (fun x => a + n * f x) ⁻¹' Ico 0 1

omit [MeasurableSpace X] in
theorem mem_strip {D : Set X} {f : X → ℝ} {n : ℕ} {a : ℝ} {x : X} :
    x ∈ strip D f n a ↔ x ∈ D ∧ a + n * f x ∈ Ico 0 1 := Iff.rfl

theorem strip_measurable {D : Set X} {f : X → ℝ} (hD : MeasurableSet D)
    (hf : Measurable f) (n : ℕ) (a : ℝ) : MeasurableSet (strip D f n a) :=
  hD.inter (measurableSet_Ico.preimage (measurable_const.add (hf.const_mul _)))

def slices (D : Set X) (E : Set Y) (f : Y → ℝ) (n : ℕ) (a : X → ℝ) :=
  {p : X × Y | p.1 ∈ D ∧ p.2 ∈ strip E f n (a p.1)}

theorem slices_measurable {D : Set X} {E : Set Y} {f : Y → ℝ} {n : ℕ} {a : X → ℝ}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hf : Measurable f) (ha : Measurable a) :
    MeasurableSet (slices D E f n a) :=
  (hD.preimage measurable_fst).inter ((hE.preimage measurable_snd).inter
    (measurableSet_Ico.preimage ((ha.comp measurable_fst).add ((hf.comp measurable_snd).const_mul _))))

theorem slices_mass (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {D : Set X} {E : Set Y} {f : Y → ℝ} {n : ℕ} {a : X → ℝ}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hf : Measurable f) (ha : Measurable a)
    {Z : ℝ≥0∞} (hZ : ∀ b, ν (strip E f n b) = Z) :
    μ.prod ν (slices D E f n a) = μ D * Z := by
  rw [Measure.prod_apply (slices_measurable hD hE hf ha)]
  have he (x : X) : ν (Prod.mk x ⁻¹' slices D E f n a) = D.indicator (fun _ => Z) x := by
    by_cases hx : x ∈ D
    · have h : Prod.mk x ⁻¹' slices D E f n a = strip E f n (a x) := by
        ext y
        exact and_iff_right hx
      rw [h,hZ,indicator_of_mem hx]
    · have h : Prod.mk x ⁻¹' slices D E f n a = ∅ := by
        ext y
        simp only [slices,mem_preimage,mem_ofPred_eq,hx,false_and,notMem_empty]
      rw [h,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ,mul_comm]

def joint (f : X → ℝ) (g : Y → ℝ) (k : ℕ) :=
  {p : X × Y | f p.1 ∈ Ico 0 1 ∧ k * f p.1 + g p.2 ∈ Ico 0 1}

theorem joint_measurable {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (k : ℕ) : MeasurableSet (joint f g k) :=
  (measurableSet_Ico.preimage (hf.comp measurable_fst)).inter (measurableSet_Ico.preimage
    (((hf.comp measurable_fst).const_mul _).add (hg.comp measurable_snd)))

theorem joint_mass (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {D : Set X} {E : Set Y} {f : X → ℝ} {g : Y → ℝ} (k : ℕ)
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hf : Measurable f) (hg : Measurable g)
    {Z : ℝ≥0∞} (hZ : ∀ b, ν (strip E g 1 b) = Z) :
    μ.prod ν ((D ×ˢ E) ∩ joint f g k) = μ (strip D f 1 0) * Z := by
  have he : (D ×ˢ E) ∩ joint f g k =
      slices (strip D f 1 0) E g 1 (fun x => k * f x) := by
    ext p
    simp only [joint,slices,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_strip,Nat.cast_one,
      one_mul,zero_add]
    tauto
  rw [he]
  exact slices_mass μ ν (strip_measurable hD hf _ _) hE hg (hf.const_mul _) hZ

variable {Z : Type} [MeasurableSpace Z]

/-- The outer scalar is the determinant character. The inner scalar multiplies the
determinant of the first factor by its m-th power. -/
theorem coordinate_mass (μ : Measure X) (ν : Measure Y)
    (μT : Measure T) (μZ : Measure Z) [SFinite μT] [SFinite μZ] (m k : ℕ) (hm : 0 < m)
    {U : Set T} {V : Set Z} {f : X → ℝ} {g : Y → ℝ} {L : T → ℝ} {b : Z → ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hf : Measurable f) (hg : Measurable g)
    (hL : Measurable L) (hb : Measurable b)
    {C : ℝ≥0∞} (hC : ∀ n : ℕ, 0 < n → ∀ a, μT (strip U L n a) = C / n)
    (φ : T × Z × T → X × Y) (hφ : Function.Injective φ)
    (hp : MeasurePreserving φ (μT.prod (μZ.prod μT)) (μ.prod ν))
    (hD : MeasurableSet (φ '' (U ×ˢ (V ×ˢ U))))
    (hd : ∀ u z t, f (φ (u,z,t)).1 = b z + m * L t)
    (hc : ∀ u z t, k * f (φ (u,z,t)).1 + g (φ (u,z,t)).2 = L u) :
    μ.prod ν ((φ '' (U ×ˢ (V ×ˢ U))) ∩ joint f g k) = C ^ 2 / m * μZ V := by
  rw [←hp.map_eq,Measure.map_apply hp.measurable (hD.inter (joint_measurable hf hg k)),
    preimage_inter,Set.preimage_image_eq _ hφ]
  have he : (U ×ˢ (V ×ˢ U)) ∩ φ ⁻¹' joint f g k = strip U L 1 0 ×ˢ slices V U L m b := by
    ext ⟨u,z,t⟩
    simp only [joint,slices,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_preimage,mem_strip,
      Nat.cast_one,one_mul,zero_add,hc]
    rw [hd]
    tauto
  rw [he,Measure.prod_prod,slices_mass μZ μT hV hU hL hb (hC m hm),hC 1 (by decide)]
  simp only [Nat.cast_one,pow_two,div_eq_mul_inv,inv_one,mul_one]
  ac_rfl

variable {A B : Type} [Group A] [Group B] [Group X] [Group Y] [Countable A] [Countable B]

theorem product_mass (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (μT : Measure T) (μZ : Measure Z) [SFinite μT] [SFinite μZ] (m k : ℕ) (hm : 0 < m)
    {δ : A →* X} {η : B →* Y}
    {D : Set X} {E : Set Y} {U : Set T} {V : Set Z}
    {f : X → ℝ} {g : Y → ℝ} {L : T → ℝ} {b : Z → ℝ}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hf : Measurable f) (hg : Measurable g) (hL : Measurable L) (hb : Measurable b)
    (hδ : RightDomain δ D) (hη : RightDomain η E)
    (hi : ∀ a x, f (x * δ a) = f x) (hj : ∀ a y, g (y * η a) = g y)
    (hμ : ∀ a, MeasurePreserving (fun x => x * δ a) μ μ)
    (hν : ∀ a, MeasurePreserving (fun y => y * η a) ν ν)
    {P Q C : ℝ≥0∞} (hP : μ (strip D f 1 0) = P) (hQ : ∀ a, ν (strip E g 1 a) = Q)
    (hC : ∀ n : ℕ, 0 < n → ∀ a, μT (strip U L n a) = C / n)
    (φ : T × Z × T → X × Y) (hφ : Function.Injective φ)
    (hp : MeasurePreserving φ (μT.prod (μZ.prod μT)) (μ.prod ν))
    (hM : MeasurableSet (φ '' (U ×ˢ (V ×ˢ U))))
    (hR : RightDomain (δ.prodMap η) (φ '' (U ×ˢ (V ×ˢ U))))
    (hd : ∀ u z t, f (φ (u,z,t)).1 = b z + m * L t)
    (hc : ∀ u z t, k * f (φ (u,z,t)).1 + g (φ (u,z,t)).2 = L u) :
    P * Q = C ^ 2 / m * μZ V := by
  rw [←hP,←joint_mass μ ν k hD hE hf hg hQ,
    ←coordinate_mass μ ν μT μZ m k hm hU hV hf hg hL hb hC φ hφ hp hM hd hc]
  refine (hδ.prod hη).compare _ hR (fun a => (hμ a.1).prod (hν a.2))
    (hD.prod hE) hM (joint_measurable hf hg k) ?_
  rintro ⟨a,b⟩ ⟨x,y⟩
  change (f (x * δ a) ∈ Ico 0 1 ∧ k * f (x * δ a) + g (y * η b) ∈ Ico 0 1) ↔ _
  rw [hi,hj]
  rfl

end SelmerRank.HigherWeilPair
