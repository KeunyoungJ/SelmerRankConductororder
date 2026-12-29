import SelmerRank.CubicShellGraph

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank.CubicPoint
open QuarticPoint
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup D] [Module ℝ D]

theorem cubicShellWindowGraph_definable {Ω : (P × ArchPair K) × D → Prop}
    (hΩ : RealExpRegion _ Ω) (d₀ : ℝ) :
    RealExpRegion _ (cubicShellWindowGraph Ω d₀) := by
  let E := (CubicShellParams K P × (Fin 10 → mixedSpace K)) × CubicShellWitness K D
  let l := LinearMap.fst ℝ (CubicShellParams K P × (Fin 10 → mixedSpace K)) (CubicShellWitness K D)
  let k := LinearMap.snd ℝ (CubicShellParams K P × (Fin 10 → mixedSpace K)) (CubicShellWitness K D)
  let u := (LinearMap.fst ℝ (CubicShellParams K P) ((Fin 10 → mixedSpace K))).comp l
  let y := (LinearMap.snd ℝ (CubicShellParams K P) ((Fin 10 → mixedSpace K))).comp l
  let bounds := (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × CubicArchMatrix K × P)).comp u
  let sm := (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × CubicArchMatrix K × P)).comp u
  let s := (LinearMap.fst ℝ ℝ (CubicArchMatrix K × P)).comp sm
  let mt := (LinearMap.snd ℝ ℝ (CubicArchMatrix K × P)).comp sm
  let m := (LinearMap.fst ℝ (CubicArchMatrix K) P).comp mt
  let t := (LinearMap.snd ℝ (CubicArchMatrix K) P).comp mt
  let pw := (LinearMap.fst ℝ ((ArchPair K × CubicWindowWitness K)) D).comp k
  let d := (LinearMap.snd ℝ ((ArchPair K × CubicWindowWitness K)) D).comp k
  let p := (LinearMap.fst ℝ (ArchPair K) (CubicWindowWitness K)).comp pw
  let w := (LinearMap.snd ℝ (ArchPair K) (CubicWindowWitness K)).comp pw
  let A := (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K)).comp p
  let B := (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K)).comp p

  let pm (v : InfinitePlace K) (i j : Fin 10) : CubicArchMatrix K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 10 => ℂ) j).comp
      ((LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 10 => Fin 10 → ℂ) i).comp
        (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin 10 → Fin 10 → ℂ) v))
  let pmw (v : InfinitePlace K) (i j : Fin 3) : CubicWindowMatrix K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℂ) j).comp
      ((LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => Fin 3 → ℂ) i).comp
        (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Mat3 ℂ) v))
  let co (i : Fin 10) := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 10 => mixedSpace K) i).comp y
  refine (archDomain_definable.comp p).and
    ((RealExpRegion.le (.linear ((LinearMap.fst ℝ ℝ ℝ).comp bounds)) (archHeight_definable.comp p)).and
     ((RealExpRegion.lt (archHeight_definable.comp p) (.linear ((LinearMap.snd ℝ ℝ ℝ).comp bounds))).and
      ((hΩ.comp ((t.prod p).prod d)).and ?_)))
  apply cubicWindowGraph_definable d₀ (fun z => cubicShellCoords (p z) (s z))
    (fun z => cubicShellAction (m z) (y z)) w
  · intro v i
    have hs := RealExpScalar.linear s
    have ha := RealExpComplex.linear ((archMixedLinear v).comp A)
    have hb := RealExpComplex.linear ((archMixedLinear v).comp B)
    simp only [cubicShellCoords,div_eq_mul_inv,←Complex.ofReal_pow,←Complex.ofReal_inv]
    exact (complexPoly_ofReal hs).mul (RealExpComplex.sectionCoeff _ _
      (ha.mul (complexPoly_ofReal (hs.pow 4).inv)) (hb.mul (complexPoly_ofReal (hs.pow 6).inv)) i)
  · exact fun v i => RealExpComplex.sum _ _ (fun j _ =>
      (RealExpComplex.linear ((pm v i j).comp m)).mul (RealExpComplex.linear ((archMixedLinear v).comp (co j))))
  · exact fun v i j => RealExpComplex.linear ((pmw v i j).comp
      ((LinearMap.fst ℝ (CubicWindowMatrix K) (CubicWindowMatrix K)).comp w))
  · exact fun v i j => RealExpComplex.linear ((pmw v i j).comp
      ((LinearMap.snd ℝ (CubicWindowMatrix K) (CubicWindowMatrix K)).comp w))

end SelmerRank.CubicPoint
