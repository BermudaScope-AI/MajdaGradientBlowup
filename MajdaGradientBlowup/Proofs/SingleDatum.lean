import MajdaGradientBlowup.Cutoff
import MajdaGradientBlowup.PacketInitial

/-! The physical single-packet datum in v10 §5 and clause SP2.
Natural component indices 0,1,2 correspond to the manuscript's 1,2,3. -/
noncomputable section
open Set MajdaGradientBlowup
open scoped Topology ContDiff

namespace MajdaGradientBlowup.Proofs.SingleDatum

private def wave (ε k x : ℝ) := 16*ε*cutoff x*Real.sin (k*x/ε)

private def transverse (ε x : ℝ) := -(2*wave ε 1 x+wave ε 2 x)/4

private theorem physical_packet (ε : ℝ) :
    packetDatum ε = fun x ↦ ![2*P (transverse ε x), transverse ε x, -(2*wave ε 1 x)] := by
  funext x
  simp [packetDatum,transverse,wave]

private theorem osc_bound {ε : ℝ} (he : 0 ≤ ε) (k x : ℝ) : |wave ε k x| ≤ 16*ε := by
  have hχ := (Datum.cutoff_bounds x).1
  rw [wave,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*ε*cutoff x)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_of_le_one_right (by positivity) (Datum.cutoff_bounds x).2)

private theorem dy_linear_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |-(2*a+b)/4| ≤ (2*A+B)/4 := by
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := abs_add_le (2*a) b
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h,ha,hb]

private theorem logcosh_le (x : ℝ) : |P x| ≤ |x| := by
  have h : LipschitzWith 1 Geometry.P := lipschitzWith_of_nnnorm_deriv_le
    (fun y ↦ (Geometry.hasDerivAt_P y).differentiableAt) (fun y ↦ by
      change ‖deriv Geometry.P y‖ ≤ (1:ℝ)
      rw [(Geometry.hasDerivAt_P y).deriv,Real.norm_eq_abs]
      exact (Real.abs_tanh_lt_one _).le)
  simpa [Real.dist_eq,P,Geometry.P] using h.dist_le_mul x 0

theorem state_bound {ε : ℝ} (he : 0 ≤ ε) (x : ℝ) : ‖packetDatum ε x‖ ≤ 32*ε := by
  have h₁ := osc_bound he 1 x
  have h₂ := osc_bound he 2 x
  have hy : |transverse ε x| ≤ 12*ε := by
    have h := dy_linear_bound h₁ h₂
    change |-(2*wave ε 1 x + wave ε 2 x)/4| ≤ 12*ε
    linarith only [h]
  rw [physical_packet]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 32*ε)).2
  intro i
  fin_cases i
  · change |2*P (transverse ε x)| ≤ 32*ε
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [logcosh_le (transverse ε x),hy,he]
  · change |transverse ε x| ≤ 32*ε
    linarith only [hy,he]
  · change |-(2*wave ε 1 x)| ≤ 32*ε
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h₁]

private theorem wave_deriv {ε : ℝ} (he : 0 < ε) (k x : ℝ) :
    HasDerivAt (wave ε k)
      (16*(ε*deriv cutoff x*Real.sin (k*x/ε)+k*cutoff x*Real.cos (k*x/ε))) x := by
  have hχ := (Datum.cutoff_smooth.differentiable (by simp) x).hasDerivAt.const_mul (16*ε)
  have hs := (((hasDerivAt_id x).const_mul k).div_const ε).sin
  convert hχ.mul hs using 1 <;> first | rfl | (simp only [id_eq,mul_one]; field_simp [he.ne'])

private theorem wave_deriv_bound {ε : ℝ} (he : 0 < ε) (k x : ℝ) :
    |deriv (wave ε k) x| ≤ 16*(ε+|k|) := by
  rw [(wave_deriv he k x).deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos he]
    calc
      _ ≤ (ε*1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (Cutoff.cutoff_deriv_le_one _) he.le)
        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_mul,abs_mul,abs_of_nonneg (Datum.cutoff_bounds x).1]
    calc
      _ ≤ (|k| * 1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (Datum.cutoff_bounds x).2 (abs_nonneg _))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem gradient_bound {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (x : ℝ) :
    ‖deriv (packetDatum ε) x‖ ≤ 64 := by
  let a := deriv (wave ε 1) x
  let b := deriv (wave ε 2) x
  let dy := -(2*a+b)/4
  have ha : HasDerivAt (wave ε 1) a x := (wave_deriv he _ x).differentiableAt.hasDerivAt
  have hb : HasDerivAt (wave ε 2) b x := (wave_deriv he _ x).differentiableAt.hasDerivAt
  have hy : HasDerivAt (transverse ε) dy x := ((ha.const_mul 2).add hb).neg.div_const 4
  have hd : HasDerivAt (packetDatum ε)
      ![2*(Real.tanh (transverse ε x)*dy),dy,-(2*a)] x := by
    rw [physical_packet]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ((Geometry.hasDerivAt_P _).comp x hy).const_mul 2
    · exact hy
    · exact (ha.const_mul 2).neg
  have ha' : |a| ≤ 16*(ε+1) := by simpa only [abs_one] using wave_deriv_bound he 1 x
  have hb' : |b| ≤ 16*(ε+2) := by simpa only [abs_of_pos (by norm_num : (0:ℝ)<2)] using wave_deriv_bound he 2 x
  have hy' : |dy| ≤ 28 := by
    have h := dy_linear_bound ha' hb'
    change |-(2*a+b)/4| ≤ 28
    linarith only [h,he1]
  rw [hd.deriv]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 64)).2
  intro i
  fin_cases i
  · change |2*(Real.tanh (transverse ε x)*dy)| ≤ 64
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (Real.abs_tanh_lt_one (transverse ε x)).le hy' (abs_nonneg _) (by norm_num)
    linarith only [h]
  · change |dy| ≤ 64
    linarith only [hy']
  · change |-(2*a)| ≤ 64
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ha',he1]

theorem tsupport_subset (ε : ℝ) : tsupport (packetDatum ε) ⊆ Icc (-3:ℝ) 3 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! h
  have hh : 3 ≤ |x| := by
    by_contra! h'
    exact h ⟨(by linarith [(abs_lt.mp h').1]),(by linarith [(abs_lt.mp h').2])⟩
  have hz : packetDatum ε x=0 := by
    ext i
    fin_cases i <;> simp [packetDatum,Datum.cutoff_vanishes hh,P]
  exact hx hz

/-- SP2 for the entire range 0<ε≤1 stated in §5, including all ε allowed by (SP). -/
theorem SP2 {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ContDiff ℝ ∞ (packetDatum ε) ∧ HasCompactSupport (packetDatum ε) ∧
      tsupport (packetDatum ε) ⊆ Icc (-3:ℝ) 3 ∧
      (∀ x, ‖packetDatum ε x‖ ≤ 32*ε) ∧ (∀ x, ‖deriv (packetDatum ε) x‖ ≤ 64) :=
  ⟨Datum.packetDatum_smooth ε,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_subset ε),
    tsupport_subset ε,state_bound he.le,gradient_bound he he1⟩

theorem SP2_at_threshold {S ε : ℝ} (hs : S ∈ Ioo 0 (1:ℝ)) (he : 0 < ε)
    (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402) :
    ContDiff ℝ ∞ (packetDatum ε) ∧ HasCompactSupport (packetDatum ε) ∧
      tsupport (packetDatum ε) ⊆ Icc (-3:ℝ) 3 ∧
      (∀ x, ‖packetDatum ε x‖ ≤ 32*ε) ∧ (∀ x, ‖deriv (packetDatum ε) x‖ ≤ 64) := by
  apply SP2 he
  have hp : (1-S)^326402 ≤ 1 := pow_le_one₀ (by linarith only [hs.2]) (by linarith only [hs.1])
  exact hf.trans ((mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (1/3106368:ℝ))).trans (by norm_num))

/-- The same fixed sum as Definition 5.1, applying SP2 termwise by local finiteness. -/
theorem fixed_datum_bounds (x : ℝ) :
    ‖datum x‖ ≤ 32*(1/3106368:ℝ) ∧ ‖deriv datum x‖ ≤ 64 := by
  obtain ⟨k,hk⟩ := Datum.locally_a_term x
  rw [hk.eq_of_nhds,hk.deriv_eq]
  have he := (Scales.actual_frequency k).1
  have hs := Datum.actual_scale_pos k
  have hpow : (1-scale k)^326402 ≤ 1 := pow_le_one₀
    (by linarith only [Datum.actual_scale_lt_one k]) (by linarith only [hs])
  have hc : freqParam k ≤ 1/3106368 := by
    rw [(Scales.actual_frequency k).2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (1/3106368:ℝ))
  have hd : deriv (Datum.term k) x = scale k •
      deriv (packetDatum (freqParam k)) (scale k*(x-center k)) := by
    calc
      _ = deriv (fun y ↦ packetDatum (freqParam k) (scale k*y)) (x-center k) :=
        deriv_comp_sub_const _ _ _
      _ = _ := deriv_comp_mul_left (scale k) (packetDatum (freqParam k)) (x-center k)
  refine ⟨(state_bound he.le (scale k*(x-center k))).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num)),?_⟩
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (gradient_bound he (Datum.freq_le_one k) _) hs.le).trans
    (mul_le_of_le_one_left (by norm_num) (Datum.actual_scale_lt_one k).le)

theorem dataClass_from_paper : DataClass datum :=
  ⟨Datum.smooth_datum.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤)),
    ⟨32*(1/3106368:ℝ)+64,fun x ↦ add_le_add (fixed_datum_bounds x).1 (fixed_datum_bounds x).2⟩⟩

end MajdaGradientBlowup.Proofs.SingleDatum
