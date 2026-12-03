import MajdaGradientBlowup.Proofs.QuotedTheorem69
import Mathlib.Topology.MetricSpace.Thickening

/-! The short-time range and the restart argument of Theorem 6.9. The cited
local theory supplies solutions and uniqueness, including a common length
for restarts with a common Sobolev bound and fixed interior state margin. -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped ContDiff Topology BoundedContinuousFunction

namespace MajdaGradientBlowup.Proofs.PaperRoute

def SymmetricCoefficients {m : ℕ} (G : Set (State m)) (A S : CoeffField m) : Prop :=
  IsOpen G ∧ smoothCoefficientsOn A G ∧ smoothCoefficientsOn S G ∧
    ∀ U ∈ G, (S U).PosDef ∧ (S U * A U).IsSymm

def SobolevInitial {m : ℕ} (G : Set (State m)) (k : ℕ)
    (φ : ℝ → State m) (J : SobolevJets.JetFamily m) : Prop :=
  Continuous φ ∧ (∀ x, φ x ∈ G) ∧
    SobolevJets.WeakJetFamilyOn (fun _ ↦ φ) J k {0}

structure MaximalSobolevSolution {m : ℕ} (G : Set (State m)) (A : CoeffField m)
    (φ : ℝ → State m) (k : ℕ) where
  u : Field m
  J : SobolevJets.JetFamily m
  Tstar : WithTop ℝ
  positive : ((0 : ℝ) : WithTop ℝ) < Tstar
  solution : SobolevLifetime G A φ u J k Tstar
  maximal : ∀ (Tnext : WithTop ℝ), Tstar < Tnext → ∀ v N,
    SobolevLifetime G A φ v N k Tnext →
    ¬ (∀ t ∈ lifetime Tstar, ∀ x, v t x = u t x)

/-- The local existence and uniqueness input, in maximal-lifetime form.
No estimate at a finite maximal time is part of this input. The last
uniqueness assertion also identifies the L² classes of the weak derivatives,
by uniqueness of distributional derivatives. -/
structure CitedSobolevLocalTheory : Prop where
  maximal_solution : ∀ (m : ℕ) (G : Set (State m)) (A S : CoeffField m),
    SymmetricCoefficients G A S → ∀ k : ℕ, 2 ≤ k →
    ∀ (φ : ℝ → State m) (J : SobolevJets.JetFamily m),
    SobolevInitial G k φ J → ∀ (K : Set (State m)), IsCompact K → K ⊆ G →
    (∀ x, φ x ∈ interior K) → Nonempty (MaximalSobolevSolution G A φ k)
  uniform_restart : ∀ (m : ℕ) (G : Set (State m)) (A S : CoeffField m),
    SymmetricCoefficients G A S → ∀ k : ℕ, 2 ≤ k →
    ∀ (K₁ K₂ : Set (State m)), IsCompact K₁ → IsCompact K₂ →
    K₁ ⊆ interior K₂ → K₂ ⊆ G → ∀ B : ℝ,
    ∃ δ > 0, ∀ (φ : ℝ → State m) (J : SobolevJets.JetFamily m),
      SobolevInitial G k φ J → (∀ x, φ x ∈ K₁) → normHk J k 0 ≤ B →
      ∃ v N, quasilinearSobolevOn G A φ v N k (Ico 0 δ)
  unique_on_overlap : ∀ (m : ℕ) (G : Set (State m)) (A S : CoeffField m),
    SymmetricCoefficients G A S → ∀ k : ℕ, 2 ≤ k →
    ∀ (φ : ℝ → State m) (u v : Field m) (J N : SobolevJets.JetFamily m)
      (I : Set ℝ), OrdConnected I → 0 ∈ I → I ⊆ Ici 0 →
    (∃ K : Set (State m), IsCompact K ∧ K ⊆ G ∧ ∀ x, φ x ∈ K) →
    quasilinearSobolevOn G A φ u J k I →
    quasilinearSobolevOn G A φ v N k I →
    (∀ t ∈ I, ∀ x, u t x = v t x) ∧
      ∀ t ∈ I, ∀ j ≤ k, ∀ i,
        SobolevJets.lpSliceOfFamily J j i t = SobolevJets.lpSliceOfFamily N j i t

/-- The continuous H¹-to-bounded-continuous-functions embedding, applied
to the continuous representative of the solution as a time curve. -/
def CitedUniformSobolevEmbedding : Prop :=
  ∀ (m k : ℕ) (u : Field m) (J : SobolevJets.JetFamily m) (I : Set ℝ),
    1 ≤ k → ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (I ×ˢ univ) →
    SobolevJets.WeakJetFamilyOn u J k I → SobolevJets.TimeRegularFamilyOn J k I →
    ∃ f : ℝ → (ℝ →ᵇ State m), ContinuousOn f I ∧
      ∀ t ∈ I, ∀ x, f t x = u t x

theorem restrict_sobolev_solution {m k : ℕ} {G : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {I L : Set ℝ}
    (h : quasilinearSobolevOn G A φ u J k I) (hsub : L ⊆ I) :
    quasilinearSobolevOn G A φ u J k L := by
  obtain ⟨hc,hinit,hpde,hjet,htime⟩ := h
  exact ⟨hc.mono (fun _ hz ↦ ⟨hsub hz.1,hz.2⟩),hinit,
    fun t ht x ↦ ⟨(hpde t (hsub ht) x).1,(hpde t (hsub ht) x).2.mono hsub⟩,
    ⟨fun t ht ↦ hjet.1 t (hsub ht),fun t ht ↦ hjet.2.1 t (hsub ht),
      fun t ht ↦ hjet.2.2 t (hsub ht)⟩,
    fun j hj i ↦ (htime.1 j hj i).mono hsub,
    fun j hj i ↦ (htime.2 j hj i).mono hsub⟩

private theorem translate_solution {m k : ℕ} {G : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {I L : Set ℝ}
    (h : quasilinearSobolevOn G A φ u J k I) (s : ℝ)
    (hsub : MapsTo (s + ·) L I) :
    quasilinearSobolevOn G A (u s) (fun t ↦ u (s+t)) (fun j t ↦ J j (s+t)) k L := by
  have ht : ContDiff ℝ 1 (s + · : ℝ → ℝ) := contDiff_const.add contDiff_id
  obtain ⟨hc,_,hpde,hjet,htime⟩ := h
  refine ⟨hc.comp
      (show ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ (s+z.1,z.2)) (L ×ˢ univ) from
        ((ht.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ hz ↦ ⟨hsub hz.1,hz.2⟩), by simp, ?_, ?_, ?_⟩
  · intro t htm x
    have ds : HasDerivWithinAt (fun r : ℝ ↦ s+r) 1 L t :=
      ((hasDerivAt_id t).const_add s).hasDerivWithinAt
    have d := (hpde (s+t) (hsub htm) x).2.scomp t ds hsub
    exact ⟨(hpde _ (hsub htm) x).1, by simpa only [one_smul, Function.comp_def] using d⟩
  · exact ⟨fun t htm ↦ hjet.1 _ (hsub htm),fun t htm ↦ hjet.2.1 _ (hsub htm),
      fun t htm ↦ hjet.2.2 _ (hsub htm)⟩
  · exact ⟨fun j hj i ↦ (htime.1 j hj i).comp ht.continuous.continuousOn hsub,
      fun j hj i ↦ (htime.2 j hj i).comp ht.contDiffOn hsub⟩

/-- Time-local gluing across overlapping intervals. The L² classes are used
only to glue the time regularity of the spatial weak derivatives. -/
private theorem paste_solutions {m k : ℕ} {G : Set (State m)} {A : CoeffField m}
    {φ χ : ℝ → State m} {u v : Field m} {J N : SobolevJets.JetFamily m}
    {I I₁ I₂ : Set ℝ} (h₀ : 0 ∈ I₁)
    (h₁ : quasilinearSobolevOn G A φ u J k I₁)
    (h₂ : quasilinearSobolevOn G A χ v N k I₂)
    (hcover : ∀ t ∈ I, (t ∈ I₁ ∧ I₁ ∈ 𝓝[I] t) ∨ (t ∈ I₂ ∧ I₂ ∈ 𝓝[I] t))
    (hu : ∀ t ∈ I₁ ∩ I₂, ∀ x, u t x = v t x)
    (hJ : ∀ t ∈ I₁ ∩ I₂, ∀ j ≤ k, ∀ i,
      SobolevJets.lpSliceOfFamily J j i t = SobolevJets.lpSliceOfFamily N j i t) :
    ∃ q Z, quasilinearSobolevOn G A φ q Z k I ∧ ∀ t ∈ I₁, ∀ x, q t x = u t x := by
  classical
  let q : Field m := fun t ↦ if t ∈ I₁ then u t else v t
  let Z : SobolevJets.JetFamily m := fun j t ↦ if t ∈ I₁ then J j t else N j t
  have q₁ (t : ℝ) (ht : t ∈ I₁) : q t = u t := by simp [q,ht]
  have q₂ (t : ℝ) (ht : t ∈ I₂) : q t = v t := by
    by_cases ht' : t ∈ I₁
    · exact (q₁ t ht').trans (funext (hu t ⟨ht',ht⟩))
    · simp [q,ht']
  have z₁ (t : ℝ) (ht : t ∈ I₁) (j : ℕ) :
      Z j t = J j t := by simp [Z,ht]
  have z₂ (t : ℝ) (ht : t ∉ I₁) (j : ℕ) :
      Z j t = N j t := by simp [Z,ht]
  have lp₁ (t : ℝ) (ht : t ∈ I₁) (j : ℕ) (i : Fin m) :
      SobolevJets.lpSliceOfFamily Z j i t = SobolevJets.lpSliceOfFamily J j i t := by
    simp only [SobolevJets.lpSliceOfFamily, z₁ t ht j]
  have lp₂ (t : ℝ) (ht : t ∈ I₂) (j : ℕ) (hj : j ≤ k) (i : Fin m) :
      SobolevJets.lpSliceOfFamily Z j i t = SobolevJets.lpSliceOfFamily N j i t := by
    by_cases ht' : t ∈ I₁
    · exact (lp₁ t ht' j i).trans (hJ t ⟨ht',ht⟩ j hj i)
    · simp only [SobolevJets.lpSliceOfFamily, z₂ t ht' j]
  refine ⟨q,Z,?_,fun t ht x ↦ congrFun (q₁ t ht) x⟩
  rcases h₁ with ⟨hc₁,hinit,hp₁,hw₁,hT₁⟩
  rcases h₂ with ⟨hc₂,_,hp₂,hw₂,hT₂⟩
  have hN {L : Set ℝ} {t x : ℝ} (hL : L ∈ 𝓝[I] t) :
      L ×ˢ (univ : Set ℝ) ∈ 𝓝[I ×ˢ univ] (t,x) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod hL univ_mem
  refine ⟨?_,fun x ↦ (congrFun (q₁ 0 h₀) x).trans (hinit x),?_,?_,?_⟩
  · intro z hz
    rcases hcover z.1 hz.1 with ⟨ht,hN₁⟩ | ⟨ht,hN₂⟩
    · exact ((hc₁ z ⟨ht,trivial⟩).congr_of_mem
        (fun y hy ↦ congrFun (q₁ y.1 hy.1) y.2) ⟨ht,trivial⟩).mono_of_mem_nhdsWithin (hN hN₁)
    · exact ((hc₂ z ⟨ht,trivial⟩).congr_of_mem
        (fun y hy ↦ congrFun (q₂ y.1 hy.1) y.2) ⟨ht,trivial⟩).mono_of_mem_nhdsWithin (hN hN₂)
  · intro t ht x
    rcases hcover t ht with ⟨ht₁,hN₁⟩ | ⟨ht₂,hN₂⟩
    · rw [q₁ t ht₁]
      exact ⟨(hp₁ t ht₁ x).1, ((hp₁ t ht₁ x).2.congr_of_mem
        (fun r hr ↦ congrFun (q₁ r hr) x) ht₁).mono_of_mem_nhdsWithin hN₁⟩
    · rw [q₂ t ht₂]
      exact ⟨(hp₂ t ht₂ x).1, ((hp₂ t ht₂ x).2.congr_of_mem
        (fun r hr ↦ congrFun (q₂ r hr) x) ht₂).mono_of_mem_nhdsWithin hN₂⟩
  · refine ⟨?_,?_,?_⟩
    · intro t ht x
      by_cases h₁t : t ∈ I₁
      · rw [z₁ t h₁t,q₁ t h₁t]; exact hw₁.1 t h₁t x
      · have h₂t := ((hcover t ht).resolve_left (fun h ↦ h₁t h.1)).1
        rw [z₂ t h₁t,q₂ t h₂t]; exact hw₂.1 t h₂t x
    · intro t ht j hj i
      by_cases h₁t : t ∈ I₁
      · simpa only [z₁ t h₁t j] using hw₁.2.1 t h₁t j hj i
      · have h₂t := ((hcover t ht).resolve_left (fun h ↦ h₁t h.1)).1
        simpa only [z₂ t h₁t j] using hw₂.2.1 t h₂t j hj i
    · intro t ht j hj i f hf hs
      by_cases h₁t : t ∈ I₁
      · simpa only [z₁ t h₁t j,z₁ t h₁t (j+1)] using hw₁.2.2 t h₁t j hj i f hf hs
      · have h₂t := ((hcover t ht).resolve_left (fun h ↦ h₁t h.1)).1
        simpa only [z₂ t h₁t j,z₂ t h₁t (j+1)] using hw₂.2.2 t h₂t j hj i f hf hs
  · refine ⟨?_,?_⟩
    · intro j hj i t ht
      rcases hcover t ht with ⟨ht₁,hN₁⟩ | ⟨ht₂,hN₂⟩
      · exact (((hT₁.1 j hj i) t ht₁).congr_of_mem
          (fun r hr ↦ lp₁ r hr j i) ht₁).mono_of_mem_nhdsWithin hN₁
      · exact (((hT₂.1 j hj i) t ht₂).congr_of_mem
          (fun r hr ↦ lp₂ r hr j hj i) ht₂).mono_of_mem_nhdsWithin hN₂
    · intro j hj i t ht
      rcases hcover t ht with ⟨ht₁,hN₁⟩ | ⟨ht₂,hN₂⟩
      · exact (((hT₁.2 j hj i) t ht₁).congr_of_mem
          (fun r hr ↦ lp₁ r hr j i) ht₁).mono_of_mem_nhdsWithin hN₁
      · exact (((hT₂.2 j hj i) t ht₂).congr_of_mem
          (fun r hr ↦ lp₂ r hr j hj.le i) ht₂).mono_of_mem_nhdsWithin hN₂

/-- Short-time range, from convergence in spatial supremum norm and the
positive margin of the compact range of the initial datum. -/
theorem short_time_in_compact {m k : ℕ} {G K : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} (hEmbed : CitedUniformSobolevEmbedding)
    (hk : 2 ≤ k) (Q : MaximalSobolevSolution G A φ k) (hφ : Continuous φ)
    (hcomp : HasCompactSupport φ) (hin : ∀ x, φ x ∈ interior K) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ (T₁ : WithTop ℝ) < Q.Tstar ∧ ∀ t ∈ Icc 0 T₁, ∀ x, Q.u t x ∈ K := by
  have hzero : 0 ∈ lifetime Q.Tstar := ⟨le_rfl,Q.positive⟩
  have hs := Q.solution
  obtain ⟨f,hf,he⟩ := hEmbed m k Q.u Q.J (lifetime Q.Tstar) (by omega)
    hs.1.continuousOn hs.2.2.2.1 hs.2.2.2.2
  let D : Set (State m) := range φ
  have hcD : IsCompact D := hcomp.isCompact_range hφ
  have hD : D ⊆ interior K := by rintro _ ⟨x,rfl⟩; exact hin x
  obtain ⟨d,hd,hdK⟩ := hcD.exists_cthickening_subset_open isOpen_interior hD
  have hnear : f ⁻¹' Metric.ball (f 0) d ∈ 𝓝[lifetime Q.Tstar] 0 :=
    (hf 0 hzero).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hd)
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hpos : ∃ l : ℝ, 0 < l ∧ (l : WithTop ℝ) < Q.Tstar := by
    cases hT : Q.Tstar using WithTop.recTopCoe with
    | top => exact ⟨1,zero_lt_one,WithTop.coe_lt_top _⟩
    | coe T =>
      have hT0 : 0 < T := WithTop.coe_lt_coe.mp (hT ▸ Q.positive)
      exact ⟨T/2,by linarith,WithTop.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨l,hl,hlT⟩ := hpos
  let T₁ := min l (η/2)
  have hT₁ : 0 < T₁ := lt_min hl (by linarith)
  have htstar : (T₁ : WithTop ℝ) < Q.Tstar :=
    (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans_lt hlT
  refine ⟨T₁,hT₁,htstar,?_⟩
  intro t ht x
  have htl : t ∈ lifetime Q.Tstar :=
    ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt htstar⟩
  have hball : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right l (η/2)).trans_lt (by linarith))
  have hclose : dist (f t x) (f 0 x) < d :=
    (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hηsub ⟨hball,htl⟩)
  rw [he t htl x,he 0 hzero x,hs.2.1 x] at hclose
  exact interior_subset (hdK (Metric.thickening_subset_cthickening d D
    (Metric.mem_thickening_iff.mpr ⟨φ x,mem_range_self x,hclose⟩)))

/-- The two alternatives of (CT), proved by taking one of the uniformly
long restarts sufficiently close to the finite maximal time. -/
theorem continuation_by_restart {m k : ℕ} {G : Set (State m)} {A S : CoeffField m}
    {φ : ℝ → State m} (L : CitedSobolevLocalTheory)
    (hcoef : SymmetricCoefficients G A S) (hk : 2 ≤ k)
    (Q : MaximalSobolevSolution G A φ k) {T : ℝ} (hT : Q.Tstar = (T : WithTop ℝ)) :
    (∀ B : ℝ, ∀ τ ∈ Ico 0 T, ∃ t ∈ Ioo τ T, B < normHk Q.J k t) ∨
    (∀ K₁ : Set (State m), IsCompact K₁ → K₁ ⊆ G → ∀ τ ∈ Ico 0 T,
      ∃ t ∈ Ioo τ T, ∃ x, Q.u t x ∉ K₁) := by
  classical
  by_contra h
  obtain ⟨hn,hK⟩ := not_or.mp h
  push Not at hn hK
  obtain ⟨B,τN,hτN,hB⟩ := hn
  obtain ⟨K₁,hK₁,hK₁G,τK,hτK,hstate⟩ := hK
  obtain ⟨ρ,hρ,hρG⟩ := hK₁.exists_cthickening_subset_open hcoef.1 hK₁G
  let K₂ := Metric.cthickening ρ K₁
  have hinner : K₁ ⊆ interior K₂ :=
    fun y hy ↦ Metric.thickening_subset_interior_cthickening ρ K₁
      (Metric.mem_thickening_iff.mpr ⟨y,hy,by simpa using hρ⟩)
  obtain ⟨δ,hδ,hlocal⟩ :=
    L.uniform_restart m G A S hcoef k hk K₁ K₂ hK₁ hK₁.cthickening hinner hρG B
  let lo := max τN (max τK (T-δ))
  obtain ⟨r,hr,hrT⟩ := exists_between
    (show lo < T from max_lt hτN.2 (max_lt hτK.2 (by linarith)))
  have hrN : τN < r := (le_max_left _ _).trans_lt hr
  have hrK : τK < r := ((le_max_left τK (T-δ)).trans (le_max_right τN _)).trans_lt hr
  have hrδ : T < r+δ := by
    have hd := ((le_max_right τK (T-δ)).trans (le_max_right τN _)).trans_lt hr
    linarith
  have hr0 : 0 ≤ r := hτN.1.trans hrN.le
  have hI : lifetime Q.Tstar = Ico 0 T := by ext t; simp [lifetime,hT]
  have hOld : quasilinearSobolevOn G A φ Q.u Q.J k (Ico 0 T) := hI ▸ Q.solution
  have hrI : r ∈ Ico 0 T := ⟨hr0,hrT⟩
  have hφr : Continuous (Q.u r) := continuousOn_univ.mp
    (hOld.1.continuousOn.comp
      (show ContinuousOn (fun x : ℝ ↦ (r,x)) univ by fun_prop)
      (fun _ _ ↦ ⟨hrI,trivial⟩))
  let J₀ : SobolevJets.JetFamily m := fun j _ ↦ Q.J j r
  have hinit : SobolevInitial G k (Q.u r) J₀ := by
    have w := hOld.2.2.2.1
    exact ⟨hφr, fun x ↦ (hOld.2.2.1 r hrI x).1,
      ⟨fun _ _ ↦ w.1 r hrI,fun _ _ ↦ w.2.1 r hrI,fun _ _ ↦ w.2.2 r hrI⟩⟩
  obtain ⟨v,N,hNew⟩ := hlocal (Q.u r) J₀ hinit (hstate r ⟨hrK,hrT⟩)
    (hB r ⟨hrN,hrT⟩)
  have hOldShift := translate_solution hOld r
    (L := Ico 0 (T-r)) (fun t ht ↦ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hNewCommon := restrict_sobolev_solution hNew
    (show Ico 0 (T-r) ⊆ Ico 0 δ by intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨hEq,hJets⟩ := L.unique_on_overlap m G A S hcoef k hk (Q.u r)
    (fun t ↦ Q.u (r+t)) v (fun j t ↦ Q.J j (r+t)) N (Ico 0 (T-r))
    inferInstance ⟨le_rfl,sub_pos.mpr hrT⟩ (fun _ ht ↦ ht.1)
    ⟨K₁,hK₁,hK₁G,hstate r ⟨hrK,hrT⟩⟩ hOldShift hNewCommon
  have hNewShift := translate_solution hNew (-r)
    (L := Ico r (r+δ)) (fun t ht ↦ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hcover (t : ℝ) (ht : t ∈ Ico 0 (r+δ)) :
      (t ∈ Ico 0 T ∧ Ico 0 T ∈ 𝓝[Ico 0 (r+δ)] t) ∨
        (t ∈ Ico r (r+δ) ∧ Ico r (r+δ) ∈ 𝓝[Ico 0 (r+δ)] t) := by
    by_cases htT : t < T
    · exact Or.inl ⟨⟨ht.1,htT⟩,mem_of_superset
        (inter_mem_nhdsWithin _ (Iio_mem_nhds htT)) (fun _ hu ↦ ⟨hu.1.1,hu.2⟩)⟩
    · have hrt : r < t := hrT.trans_le (le_of_not_gt htT)
      exact Or.inr ⟨⟨hrt.le,ht.2⟩,mem_of_superset
        (inter_mem_nhdsWithin _ (Ioi_mem_nhds hrt)) (fun _ hu ↦ ⟨hu.2.le,hu.1.2⟩)⟩
  have hGlueU (t : ℝ) (ht : t ∈ Ico 0 T ∩ Ico r (r+δ)) (x : ℝ) :
      Q.u t x = v (-r+t) x := by
    have e := hEq (t-r) ⟨sub_nonneg.mpr ht.2.1,sub_lt_sub_right ht.1.2 r⟩ x
    rwa [show r+(t-r) = t by ring,show t-r = -r+t by ring] at e
  have hGlueJ (t : ℝ) (ht : t ∈ Ico 0 T ∩ Ico r (r+δ)) (j : ℕ) (hj : j ≤ k) (i : Fin m) :
      SobolevJets.lpSliceOfFamily Q.J j i t =
        SobolevJets.lpSliceOfFamily (fun l s ↦ N l (-r+s)) j i t := by
    have e := hJets (t-r) ⟨sub_nonneg.mpr ht.2.1,sub_lt_sub_right ht.1.2 r⟩ j hj i
    change SobolevJets.lpSliceOfFamily Q.J j i (r+(t-r)) =
      SobolevJets.lpSliceOfFamily N j i (t-r) at e
    change _ = SobolevJets.lpSliceOfFamily N j i (-r+t)
    rwa [show r+(t-r) = t by ring,show t-r = -r+t by ring] at e
  obtain ⟨q,Z,hq,hagrees⟩ := paste_solutions
    (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl,hτN.1.trans_lt hτN.2⟩)
    hOld hNewShift hcover hGlueU hGlueJ
  apply Q.maximal ((r+δ : ℝ) : WithTop ℝ)
    (by rw [hT,WithTop.coe_lt_coe]; exact hrδ) q Z
  · simpa only [SobolevLifetime,lifetime,WithTop.coe_lt_coe,Ico] using hq
  · exact fun t ht ↦ hagrees t (hI ▸ ht)

end MajdaGradientBlowup.Proofs.PaperRoute
