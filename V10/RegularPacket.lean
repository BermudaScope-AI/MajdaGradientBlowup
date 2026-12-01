import V10.SobolevContinuation
import V10.Profiles
import MajdaLi.Cone

/-! Local physical trajectories and the manuscript's external-theorem input. These structures
contain no packet tracking, common-range conclusion, or lifespan extending past the target. -/
noncomputable section
open MajdaLi Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open MajdaLi.CharacteristicEstimates MajdaLi.Compatibility

namespace V10.PaperRoute

def physical (Y : SF) (t x : ℝ) := Geometry.chart (Y (t,x))

def domain (τ : ℝ) : Set TX := Ioo 0 τ ×ˢ univ

def gauge (Y : SF) (t x : ℝ) : V :=
  (Geometry.coeff (Y (t,x))).L.mulVec (deriv (physical Y t) x)

def KS := Geometry.chart '' ((fun v : V ↦ Bounds.base.mulVec v) ''
  Metric.closedBall (0 : V) (3/40 : ℝ))

/-- Analytic input specialized to the compactly supported datum. H³ provides the local
regularity, continuity of bounded spatial profiles, and the usual finite-time CT/EQ/EE
statements for this same solution. A finite horizon beyond S also represents the case of
an infinite maximal lifetime. This is an explicitly named, uninstantiated external interface. -/
structure SobolevLocalPacket (S ε : ℝ) where
  τ : ℝ
  τpos : 0 < τ
  Y : SF
  solution : MajdaLi.Classical univ flux (fun _ ↦ 0) (packetDatum ε) (physical Y) τ
  twice : ContDiffOn ℝ 2 Y (domain τ)
  v : CharacteristicEstimates.Profiles
  p : CharacteristicEstimates.Profiles
  cv : ContinuousOn v (Ico 0 τ)
  cp : ContinuousOn p (Ico 0 τ)
  spatialDerivative : CharacteristicEstimates.Profiles
  spatialDerivative_continuous : ContinuousOn spatialDerivative (Ico 0 τ)
  spatialDerivative_eval : ∀ t ∈ Ico 0 τ, ∀ x, spatialDerivative t x = deriv (physical Y t) x
  vcoord : ∀ t ∈ Ico 0 τ, ∀ x, Y (t,x) = Bounds.base.mulVec (v t x)
  pcoord : ∀ t ∈ Ico 0 τ, ∀ x, p t x = gauge Y t x
  jets : SobolevJets.Jets
  weak_on_lifetime : SobolevJets.WeakJetOn (physical Y) jets 3 (Ico 0 τ)
  time_regular : ∀ T ∈ Ico 0 τ, SobolevJets.TimeRegularOn jets 3 (Icc 0 T)
  integrands : SobolevContinuation.RegularEnergyIntegrands (physical Y) jets 3 (Ico 0 (min τ S))
  quoted_energy :
    (∀ t ∈ Ico 0 (min τ S), ∀ x, physical Y t x ∈ KS) →
    (∀ t ∈ Ico 0 (min τ S), ∀ x, ‖deriv (physical Y t) x‖ ≤ 768/(1-S) ∧
      ‖derivWithin (fun s ↦ physical Y s x) (Ici 0) t‖ ≤ 768/(1-S)) →
    ∃ a CK : ℝ, 0 < a ∧ 0 ≤ CK ∧
      (∀ t ∈ Ico 0 (min τ S), a*SobolevContinuation.sobolevSq jets 3 t ≤
        SobolevContinuation.symEnergy (physical Y) jets 3 t) ∧
      ContinuousOn (SobolevContinuation.symEnergy (physical Y) jets 3) (Ico 0 (min τ S)) ∧
      (∀ t ∈ Ico 0 (min τ S), ∃ d,
        HasDerivWithinAt (SobolevContinuation.symEnergy (physical Y) jets 3) d (Ici t) t ∧
        d ≤ CK*(1+1536/(1-S))^2*(1+SobolevContinuation.symEnergy (physical Y) jets 3 t))
  quoted_CT :
    τ ≤ S → (∀ t ∈ Ico 0 τ, ∀ x, physical Y t x ∈ KS) →
      ∀ B : ℝ, ∃ t ∈ Ico 0 τ, B < SobolevContinuation.sobolevSq jets 3 t

private theorem dx_slice {f : SF} {z : TX} (hd : DifferentiableAt ℝ f z) :
    deriv (fun y ↦ f (z.1,y)) z.2 = dx f z := by
  have h := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt _ h).deriv

private theorem dt_slice {f : SF} {z : TX} (hd : DifferentiableAt ℝ f z) :
    deriv (fun s ↦ f (s,z.2)) z.1 = dt f z := by
  have h := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt _ h).deriv

theorem physicalEquation {S ε : ℝ} (P : SobolevLocalPacket S ε) {z : TX}
    (hz : z ∈ domain P.τ) : PhysicalEquation P.Y z := by
  have ho : IsOpen (domain P.τ) := isOpen_Ioo.prod isOpen_univ
  have h := ((P.twice z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hU := (Geometry.chart_analytic.differentiable (by simp) _).comp z h
  have hf := (Geometry.analyticFlux_statement.differentiable (by simp) _).comp z hU
  have ht := ((P.solution.2.2.1 z.1 ⟨hz.1.1.le,hz.1.2⟩ z.2).2).hasDerivAt
    (Ici_mem_nhds hz.1.1)
  change dt (Geometry.chart ∘ P.Y) z + dx (flux ∘ Geometry.chart ∘ P.Y) z = 0
  rw [← dt_slice hU, ← dx_slice hf]
  change deriv (fun s ↦ physical P.Y s z.2) z.1 + deriv (fun x ↦ flux (physical P.Y z.1 x)) z.2 = 0
  rw [ht.deriv,zero_sub,neg_add_cancel]

theorem actual_p {S ε : ℝ} (P : SobolevLocalPacket S ε) {z : TX}
    (hz : z ∈ domain P.τ) : P.p z.1 z.2 = actualGradient P.Y z := by
  have hd := ((P.twice z hz).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt
    (by norm_num)
  rw [P.pcoord _ ⟨hz.1.1.le,hz.1.2⟩]
  change (Geometry.coeff (P.Y z)).L.mulVec (deriv (fun x ↦ (Geometry.chart ∘ P.Y) (z.1,x)) z.2) = _
  rw [dx_slice ((Geometry.chart_analytic.differentiable (by simp) _).comp z hd)]
  exact projected_physical_gradient hd

private theorem initialChart {S ε} (P : SobolevLocalPacket S ε) (x : ℝ) :
    P.Y (0,x) = PacketInitial.Y₀ ε x := by
  apply Geometry.chart_bijective.injective
  exact (P.solution.2.1 x).trans (PacketInitial.physical_initial ε x).symm

theorem initial_v {S ε} (P : SobolevLocalPacket S ε) (x : ℝ) :
    P.v 0 x = PacketInitial.v₀ ε x := by
  have h := (P.vcoord 0 ⟨le_rfl,P.τpos⟩ x).symm.trans (initialChart P x)
  have e := congrArg (fun w : V ↦ Bounds.baseInv.mulVec w) h
  simpa only [PacketInitial.Y₀,Bounds.base_cancel] using e

theorem initial_p {S ε} (P : SobolevLocalPacket S ε) (x : ℝ) :
    P.p 0 x = PacketInitial.p₀ ε x := by
  rw [P.pcoord 0 ⟨le_rfl,P.τpos⟩,gauge,initialChart]
  have he : physical P.Y 0 = Geometry.chart ∘ (PacketInitial.Y₀ ε) :=
    funext fun y ↦ (P.solution.2.1 y).trans (PacketInitial.physical_initial ε y).symm
  rw [he]
  have hc := (Geometry.chart_analytic.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
    ((PacketInitial.Y₀_smooth ε).differentiable (by simp) x).hasDerivAt
  rw [hc.deriv,Geometry.fderiv_chart,Matrix.mulVec_mulVec,Geometry.Coeff.left_chart]
  exact PacketInitial.initial_projection ε x

/-- For each interior point the actual projected physical gradient has the exact
characteristic evolution. This direction starts from a physical PDE solution. -/
theorem equations {S ε} (P : SobolevLocalPacket S ε) {z : TX} (hz : z ∈ domain P.τ) :
    TimeEquation P.Y (fun z ↦ P.p z.1 z.2) z ∧ GradientEquation P.Y (fun z ↦ P.p z.1 z.2) z := by
  have ho : IsOpen (domain P.τ) := isOpen_Ioo.prod isOpen_univ
  have h := augmented_of_physical ho P.twice (fun _ h ↦ physicalEquation P h) hz
  have hloc : (fun z : TX ↦ P.p z.1 z.2) =ᶠ[𝓝 z] actualGradient P.Y :=
    Filter.mem_of_superset (ho.mem_nhds hz) fun w hw ↦ actual_p P hw
  constructor
  · change dt P.Y z = -(Geometry.coeff (P.Y z)).Rhat.mulVec (Geometry.Coeff.speeds.mulVec (P.p z.1 z.2))
    rw [show P.p z.1 z.2 = actualGradient P.Y z from hloc.self_of_nhds]
    exact h.1
  · intro i
    have hcomponent : (fun w : TX ↦ P.p w.1 w.2 i) =ᶠ[𝓝 z] (fun w ↦ actualGradient P.Y w i) := hloc.fun_comp (fun w : V ↦ w i)
    change fderiv ℝ (fun w : TX ↦ P.p w.1 w.2 i) z (1,speeds i) = coefficient (P.Y z) i * Geometry.phi (P.p z.1 z.2)
    rw [hcomponent.fderiv_eq,show P.p z.1 z.2 = actualGradient P.Y z from hloc.self_of_nhds]
    exact h.2 i

theorem diff_p {S ε} (P : SobolevLocalPacket S ε) {z : TX} (hz : z ∈ domain P.τ) (i : Fin 3) :
    DifferentiableAt ℝ (fun z : TX ↦ P.p z.1 z.2 i) z := by
  have ho : IsOpen (domain P.τ) := isOpen_Ioo.prod isOpen_univ
  have hy := (P.twice z hz).contDiffAt (ho.mem_nhds hz)
  have hdx : DifferentiableAt ℝ (fun z ↦ dx P.Y z) z :=
    ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have hl (j : Fin 3) : ContDiff ℝ ω (fun Y : V ↦ (Geometry.coeff Y).Lhat i j) := by
    have h : (fun Y : V ↦ (Geometry.coeff Y).Lhat i j) = fun Y ↦
        ∑ k : Fin 3, (Geometry.coeff Y).L i k * (Geometry.coeff Y).J k j := by
      funext Y
      exact congrArg (fun A : Geometry.Mat ↦ A i j) (Geometry.Coeff.left_chart (Geometry.coeff Y)).symm
    rw [h]
    exact ContDiff.sum fun k _ ↦ (Geometry.matrix_entries_analytic i k).2.2.mul
      (Geometry.matrix_entries_analytic k j).1
  have hcomp : DifferentiableAt ℝ (fun z ↦ actualGradient P.Y z i) z := by
    change DifferentiableAt ℝ (fun z ↦ ∑ j : Fin 3, (Geometry.coeff (P.Y z)).Lhat i j * dx P.Y z j) z
    apply DifferentiableAt.fun_sum
    intro j _
    exact (((hl j).differentiable (by simp) _).comp _ (hy.differentiableAt (by norm_num))).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp z hdx)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with w hw
  exact congrFun (actual_p P hw) i

end V10.PaperRoute
