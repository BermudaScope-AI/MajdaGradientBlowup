import MajdaGradientBlowup.EnvelopeEvolution
import MajdaGradientBlowup.SupProfiles
import MajdaGradientBlowup.Cone

/-! The actual envelope profiles and all the data used by the single-packet construction. -/

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
open MajdaGradientBlowup.Transport MajdaGradientBlowup.FinalConstruction MajdaGradientBlowup.CharacteristicEstimates

namespace MajdaGradientBlowup.Envelope

private def profile {S : ℝ} (e : Evolution S) : CharacteristicEstimates.Profiles :=
  unshiftBCF speeds e.v

private theorem profile_eq {S : ℝ} (e : Evolution S) (t x : ℝ) :
    profile e t x = phys e t x := unshiftBCF_apply _ _ _ _

private theorem jet_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E) (J : E) (t : ℝ)
    (h : HasDerivAt v J t) : ContinuousAt v t := h.continuousAt

private theorem coord_deriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → Fin m → E) (J : Fin m → E) (s : ℝ) (j : Fin m) (h : HasDerivAt v J s) :
    HasDerivAt (fun t ↦ v t j) (J j) s := (hasDerivAt_pi (φ := v) (φ' := J)).mp h j

private theorem profile_continuous {S : ℝ} (e : Evolution S) :
    ContinuousOn (profile e) (Icc 0 S) := by
  apply unshiftBCF_continuousOn
  exact fun t ht ↦ (jet_cont (E := JetSpace 3) e.v _ t (e.ode t (interval_mem e ht))).continuousWithinAt

private theorem profile_initial {S : ℝ} (e : Evolution S) (x : ℝ) :
    profile e 0 x = PacketInitial.b₀ x := by
  rw [profile_eq]
  ext j
  change (e.v 0 j).val.1 (x - speeds j*0) = PacketInitial.b₀ x j
  rw [e.initial, mul_zero, sub_zero]
  exact PacketInitial.envelopeJet_value x j

private theorem uncut_row {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    {s : ℝ} (hs : s ∈ Icc 0 S) (x : ℝ) (j : Fin 3) :
    ((jetRhs speeds (cutSource Drivers.envelope e.radius e.radius_pos)
      (cutSource_smooth envC2 e.radius e.radius_pos) (by simp [cutSource,Drivers.envelope_zero])
      s (e.v s) j).val.1 (x-speeds j*s)) = Drivers.envelope (phys e s x) j := by
  change (cutSource Drivers.envelope e.radius e.radius_pos)
    (fun k ↦ (e.v s k).val.1 ((x-speeds j*s)+(speeds j-speeds k)*s)) j = _
  have h (k : Fin 3) : (x-speeds j*s)+(speeds j-speeds k)*s = x-speeds k*s := by ring
  simp only [h]
  exact congrFun (cutSource_agrees Drivers.envelope e.radius e.radius_pos
    (field_inside e hS hs x).le) j

private theorem moving_evaluation (u : ℝ → SpatialC1) (du : SpatialC1) (y : ℝ → ℝ) (dy s : ℝ)
    (hu : HasDerivAt u du s) (hy : HasDerivAt y dy s) :
    HasDerivAt (fun t ↦ (u t).val.1 (y t)) (du.val.1 (y s) + (u s).val.2 (y s)*dy) s := by
  have h := (evaluate_derivative (u s,y s)).comp_hasDerivAt
    (f := fun r ↦ (u r,y r)) (f' := (du,dy)) s
    (HasDerivAt.prodMk (f₁ := u) (f₂ := y) hu hy)
  have he : evalDifferential (u s,y s) (du,dy) = du.val.1 (y s) + (u s).val.2 (y s)*dy := rfl
  rw [he] at h
  exact h

/-- Cross-characteristic derivative of each actual envelope component, including the spatial
derivative term when the observed component and the characteristic have different speeds. -/
private theorem trace_deriv {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    {s : ℝ} (hs : s ∈ Icc 0 S) (i j : Fin 3) (x₀ : ℝ) :
    HasDerivAt (fun t ↦ profile e t (x₀ + speeds i*t) j)
      (Drivers.envelope (profile e s (x₀+speeds i*s)) j +
        (e.v s j).val.2 ((x₀+speeds i*s)-speeds j*s) * (speeds i-speeds j)) s := by
  let x := x₀+speeds i*s
  let J := jetRhs speeds (cutSource Drivers.envelope e.radius e.radius_pos)
    (cutSource_smooth envC2 e.radius e.radius_pos) (by simp [cutSource,Drivers.envelope_zero])
    s (e.v s)
  have hj : HasDerivAt (fun t ↦ e.v t j) (J j) s :=
    coord_deriv (E := SpatialC1) e.v J s j (e.ode s (interval_mem e hs))
  have hz : HasDerivAt (fun t ↦ (x₀+speeds i*t)-speeds j*t) (speeds i-speeds j) s := by
    simpa [Pi.sub_def] using (((hasDerivAt_id s).const_mul (speeds i)).const_add x₀).sub
      ((hasDerivAt_id s).const_mul (speeds j))
  have hval : (J j).val.1 (x-speeds j*s) = Drivers.envelope (phys e s x) j := uncut_row e hS hs x j
  simp only [profile_eq]
  change HasDerivAt (fun t ↦ (e.v t j).val.1 ((x₀+speeds i*t)-speeds j*t))
    (Drivers.envelope (phys e s x) j + (e.v s j).val.2 (x-speeds j*s)*(speeds i-speeds j)) s
  rw [← hval]
  exact moving_evaluation (fun t ↦ e.v t j) (J j) (fun t ↦ (x₀+speeds i*t)-speeds j*t)
    (speeds i-speeds j) s hj hz

private theorem phys_cont_on_cone {S T X : ℝ} (e : Evolution S) (hTS : T ≤ S) :
    ContinuousOn (fun z : ℝ × ℝ ↦ profile e z.1 z.2) (Cone.backwardCone T X) := by
  have hmap : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Cone.backwardCone T X) (Icc 0 S) :=
    fun _ hz ↦ ⟨hz.1.1, hz.1.2.trans hTS⟩
  exact continuous_eval.comp_continuousOn
    (((profile_continuous e).comp continuous_fst.continuousOn hmap).prodMk continuous_snd.continuousOn)

private theorem same_characteristic {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    {s : ℝ} (hs : s ∈ Icc 0 S) (i : Fin 3) (x₀ : ℝ) :
    HasDerivAt (fun t ↦ profile e t (x₀+speeds i*t) i)
      (Drivers.envelope (profile e s (x₀+speeds i*s)) i) s := by
  simpa only [sub_self, mul_zero, add_zero] using trace_deriv e hS hs i i x₀

private theorem center_value {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    {T : ℝ} (hT : T ∈ Icc 0 S) : profile e T 0 1 = 32*Tracking.F T := by
  have hinit (y : ℝ) (hy : |y| ≤ 1) : profile e 0 y = Resonance.mass := by
    rw [profile_initial]
    funext i
    simp [PacketInitial.b₀, Datum.cutoff_plateau hy]
  have henv : Cone.EnvelopeOn T 0 (fun z ↦ profile e z.1 z.2) :=
    fun i x₀ s hs _ ↦ same_characteristic e hS ⟨hs.1.le, hs.2.le.trans hT.2⟩ i x₀
  have h := Cone.envelope_plateau hT.1 (hT.2.trans_lt hS.2) (by simpa using (hT.2.trans hS.2.le))
    (fun z ↦ profile e z.1 z.2) (phys_cont_on_cone e hT.2) hinit henv (T,0) (Cone.vertex_mem hT.1)
  exact congrFun h (1 : Fin 3)

private theorem profile_slope_bound {S : ℝ} (e : Evolution S) (hslope : ∀ s ∈ Icc 0 S,
    slopes e s ≤ 16*(Tracking.F s)^2) {s : ℝ} (hs : s ∈ Icc 0 S) (j : Fin 3) (ξ : ℝ) :
    |(e.v s j).val.2 ξ| ≤ Resonance.mass j*(Tracking.F s)^2 := by
  have h := (weighted_point true (e.v s) j ξ).trans (hslope s hs)
  change |weight j * (e.v s j).val.2 ξ| ≤ _ at h
  rw [abs_mul, abs_of_pos (factor_pos j)] at h
  apply le_of_mul_le_mul_left _ (factor_pos j)
  rw [← mul_assoc, factor_mass]
  exact h

private theorem source_bound {q : V} {F : ℝ}
    (hm : ∀ j, |q j| ≤ Resonance.mass j*F) (i : Fin 3) :
    |Drivers.envelope q i| ≤ Resonance.mass i * F^2 := by
  have h (j k : Fin 3) := mul_le_mul (hm j) (hm k) (abs_nonneg _) ((abs_nonneg _).trans (hm j))
  have h₁ := h 1 2
  have h₂ := h 0 2
  have h₃ := h 0 1
  change _ ≤ (32*F)*(16*F) at h₁
  change _ ≤ (16*F)*(16*F) at h₂
  change _ ≤ (16*F)*(32*F) at h₃
  fin_cases i
  · change |q 1*q 2/32| ≤ 16*F^2
    rw [abs_div, abs_mul]; norm_num; linarith only [h₁]
  · change |q 0*q 2/8| ≤ 32*F^2
    rw [abs_div, abs_mul]; norm_num; linarith only [h₂]
  · change |q 0*q 1/32| ≤ 16*F^2
    rw [abs_div, abs_mul]; norm_num; linarith only [h₃]

private theorem along_field {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    (hslope : ∀ s ∈ Icc 0 S, slopes e s ≤ 16*(Tracking.F s)^2)
    (i : Fin 3) (x₀ s : ℝ) (hs : s ∈ Ioo 0 S) :
    EnvelopeAt (fun t ↦ profile e t) i s x₀ := by
  let x := x₀+speeds i*s
  let q := profile e s x
  have hs' : s ∈ Icc 0 S := ⟨hs.1.le,hs.2.le⟩
  have hm (j : Fin 3) : |q j| ≤ Resonance.mass j*Tracking.F s := by
    simpa only [q, profile_eq] using field_bound e hS hs' x j
  let d := fun j ↦ Drivers.envelope q j + (e.v s j).val.2 (x-speeds j*s)*(speeds i-speeds j)
  refine ⟨hm, d, fun j ↦ trace_deriv e hS hs' i j x₀, ?_, ?_⟩
  · change Drivers.envelope q i + _*(speeds i-speeds i) = Resonance.coeff q (Resonance.carrier i)
    rw [sub_self, mul_zero, add_zero]
    fin_cases i <;> rfl
  · intro j
    have hc (k : Fin 3) : |speeds k| ≤ 1 := by fin_cases k <;> norm_num [speeds]
    have hdiff : |speeds i-speeds j| ≤ 2 := (abs_sub ..).trans
      ((add_le_add (hc i) (hc j)).trans (by norm_num))
    have hdx := profile_slope_bound e hslope hs' j (x-speeds j*s)
    have hA := source_bound hm j
    change |Drivers.envelope q j + _| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hB := mul_le_mul hdx hdiff (abs_nonneg _) ((abs_nonneg _).trans hdx)
    linarith only [hA,hB]

def dataOfEvolution {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1)
    (hslope : ∀ s ∈ Icc 0 S, slopes e s ≤ 16*(Tracking.F s)^2) : EnvelopeData S where
  profile := profile e
  continuous := profile_continuous e
  initial := profile_initial e
  bound := fun t ht x i ↦ by simpa only [profile_eq] using field_bound e hS ht x i
  center := fun _ ht ↦ center_value e hS ht
  along := along_field e hS hslope

/-- The envelope hypothesis consumed by FinalConstruction holds for every requested strip. -/
theorem envelopeData_exists {S : ℝ} (hS : S ∈ Ioo 0 1) : Nonempty (EnvelopeData S) := by
  obtain ⟨e⟩ := evolution_exists hS
  exact ⟨dataOfEvolution e hS (slopes_bound e hS)⟩

end MajdaGradientBlowup.Envelope
