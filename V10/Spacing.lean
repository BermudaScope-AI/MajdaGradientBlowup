import MajdaLi.Scales
import Mathlib.Topology.Order.OrderClosed

/-! The fixed cone separation in the manuscript's gluing lemma. The general
interval formula gives the infimum for spacing 20, radius 3, and speed 1.
Packet number k=0 is the paper's packet n=1. -/
noncomputable section
open Set Filter MajdaLi
open scoped Topology

namespace V10.Spacing

def distValues (A B : Set ℝ) : Set ℝ := {z | ∃ x ∈ A, ∃ y ∈ B, z = dist x y}
def separation (A B : Set ℝ) : ℝ := sInf (distValues A B)

theorem interval_separation {a b r q : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    separation (Icc (a-r) (a+r)) (Icc (b-q) (b+q)) = max 0 (b-a-r-q) := by
  let A := Icc (a-r) (a+r)
  let B := Icc (b-q) (b+q)
  have low : ∀ z ∈ distValues A B, max 0 (b-a-r-q) ≤ z := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    apply max_le (dist_nonneg)
    rw [Real.dist_eq]
    have h := neg_le_abs (x-y)
    linarith only [h,hx.2,hy.1]
  have hit : max 0 (b-a-r-q) ∈ distValues A B := by
    by_cases h : 0 ≤ b-a-r-q
    · refine ⟨a+r,⟨by linarith,le_rfl⟩,b-q,⟨le_rfl,by linarith⟩,?_⟩
      rw [max_eq_right h,Real.dist_eq,abs_of_nonpos (by linarith)]
      ring
    · let x := max (a-r) (b-q)
      have ha : x ∈ A := ⟨le_max_left _ _,max_le (by linarith) (by linarith)⟩
      have hb : x ∈ B := ⟨le_max_right _ _,max_le (by linarith) (by linarith)⟩
      exact ⟨x,ha,x,hb,by rw [max_eq_left (le_of_not_ge h),dist_self]⟩
  exact le_antisymm (csInf_le ⟨_,low⟩ hit) (le_csInf ⟨_,hit⟩ low)

def coneInterval (Δ R Λ : ℝ) (n : ℕ) (t : ℝ) : Set ℝ :=
  Icc (Δ*(n+1:ℝ)-(R/scale n+Λ*t)) (Δ*(n+1:ℝ)+(R/scale n+Λ*t))
def separations (Δ R Λ : ℝ) : Set ℝ := {d | ∃ n : ℕ, ∃ t ∈ Ico (0:ℝ) 1,
  d = separation (coneInterval Δ R Λ n t) (coneInterval Δ R Λ (n+1) t)}

theorem cone_distance {Δ R Λ t : ℝ} (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ)
    (ht : 0 ≤ t) (n : ℕ) :
    separation (coneInterval Δ R Λ n t) (coneInterval Δ R Λ (n+1) t) =
    max 0 (Δ-R/scale n-R/scale (n+1)-2*Λ*t) := by
  have hs (k : ℕ) : 0 < scale k := by unfold scale; positivity
  unfold coneInterval
  rw [interval_separation (by push_cast; nlinarith only [hΔ] : Δ*((n:ℝ)+1) ≤ Δ*((↑(n+1):ℝ)+1))
    (add_nonneg (div_nonneg hR (hs n).le) (mul_nonneg hΛ ht))
    (add_nonneg (div_nonneg hR (hs (n+1)).le) (mul_nonneg hΛ ht))]
  congr 1
  push_cast
  ring

theorem exact_infimum {Δ R Λ : ℝ} (hΔ : 0<Δ) (hR : 0<R) (hΛ : 0<Λ) :
    sInf (separations Δ R Λ) = max 0 (Δ-7/2*R-2*Λ) := by
  have ne : (separations Δ R Λ).Nonempty :=
    ⟨_,0,0,⟨le_rfl,zero_lt_one⟩,rfl⟩
  have inc (n : ℕ) : 1/2 ≤ scale n := by
    change _ ≤ ((n:ℝ)+1)/((n:ℝ)+2)
    rw [le_div_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have inc' (n : ℕ) : 2/3 ≤ scale (n+1) := by
    unfold scale; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have low : ∀ d ∈ separations Δ R Λ, max 0 (Δ-7/2*R-2*Λ) ≤ d := by
    rintro d ⟨n,t,ht,rfl⟩
    rw [cone_distance hΔ.le hR.le hΛ.le ht.1]
    apply max_le_max_left
    have a := div_le_div_of_nonneg_left hR.le (by norm_num : (0:ℝ)<1/2) (inc n)
    have b := div_le_div_of_nonneg_left hR.le (by norm_num : (0:ℝ)<2/3) (inc' n)
    have c := mul_le_mul_of_nonneg_left ht.2.le (by linarith only [hΛ] : 0≤2*Λ)
    linarith only [a,b,c]
  have hlim : Tendsto (fun t : ℝ ↦ max 0 (Δ-7/2*R-2*Λ*t))
      (𝓝[<] 1) (𝓝 (max 0 (Δ-7/2*R-2*Λ))) := by
    have h : Continuous (fun t : ℝ ↦ max 0 (Δ-7/2*R-2*Λ*t)) := by fun_prop
    have hh := (h.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
    simpa only [mul_one] using hh
  refine le_antisymm (ge_of_tendsto hlim ?_) (le_csInf ne low)
  have hpos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos,self_mem_nhdsWithin] with t ht hlt
  apply csInf_le ⟨_,low⟩
  refine ⟨0,t,⟨ht.le,hlt⟩,?_⟩
  rw [cone_distance hΔ.le hR.le hΛ.le ht.le]
  congr 1
  norm_num [scale]
  ring

theorem paper_gap : sInf (separations 20 3 1) = 15/2 := by
  rw [exact_infimum (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end V10.Spacing
