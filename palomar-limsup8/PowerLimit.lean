module

public import Mean

@[expose] public section
open Filter Set Finset
open scoped Topology
noncomputable section
namespace ETPower

lemma zero_coeffs {d : ℕ → ℝ} {R : ℝ} (hr : 0<R)
    (hb : Summable fun j ↦ |d j| *R^j)
    (hz : ∀ x, 0<x → x<R → HasSum (fun j ↦ d j*x^j) 0) (n : ℕ) : d n=0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdom : Summable (fun j ↦ |d (j+n)| *R^j) := by
      have h := ((summable_nat_add_iff n).2 hb).mul_right (R^n)⁻¹
      simpa [pow_add,mul_assoc,(pow_pos hr n).ne'] using h
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝[>] (0:ℝ)) hdom
      (f:=fun (x:ℝ) j ↦ d (j+n)*x^j) (g:=fun j ↦ d (j+n)*0^j)
      (fun j ↦ (((continuous_const.mul (continuous_id.pow j)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds))
      (by
        filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with x hx hx'
        intro j
        have hx0 : 0≤x := le_of_lt (show 0<x from hx)
        simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx'.le _) (abs_nonneg _))
    have hzero : ∀ᶠ x in 𝓝[>] (0:ℝ), (∑' j, d (j+n)*x^j)=0 := by
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with x hx hx'
      have hx0 : 0<x := hx
      have h := hz x hx0 hx'
      have hp := h.summable.sum_add_tsum_nat_add n
      have hi : (∑ i ∈ range n, d i*x^i)=0 := sum_eq_zero fun i hi ↦ by simp [ih i (mem_range.mp hi)]
      simp only [hi,zero_add,h.tsum_eq,pow_add,← mul_assoc,tsum_mul_right] at hp
      exact (mul_eq_zero.mp hp).resolve_right (pow_pos hx0 n).ne'
    have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun x hx ↦ hx.symm))
    simpa [zero_pow_eq] using he

lemma unique_pos {a b : ℕ → ℝ} {R : ℝ} (hr : 0<R)
    (ha : Summable (fun n ↦ a n*R^n)) (hb : Summable (fun n ↦ b n*R^n))
    (h : ∀ x, 0<x → x<R → ∃ v, HasSum (fun n ↦ a n*x^n) v ∧ HasSum (fun n ↦ b n*x^n) v) :
    a=b := by
  funext n
  apply sub_eq_zero.mp
  apply zero_coeffs (d:=fun j ↦ a j-b j) hr _ _ n
  · simpa [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_pos hr,abs_of_pos (pow_pos hr _)] using (ha.sub hb).norm
  · intro x hx hx'
    obtain ⟨v,h₁,h₂⟩ := h x hx hx'
    simpa [sub_mul] using h₁.sub h₂

lemma uf_limit {f : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ k in (↑ETMean.UF : Filter ℕ), |f k|≤B) :
    Tendsto f (↑ETMean.UF : Filter ℕ) (𝓝 (ETMean.limU f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (ETMean.UF.map f) (s:=Icc (-B) B)
    (h.mono fun _ hk ↦ abs_le.mp hk)
  exact ⟨x,hx⟩

/-- Nonnegative angular coefficient energies are recovered from their radial generating functions. -/
theorem coefficient_limits (a : ℕ → ℕ → ℝ) (G : ℕ → ℝ → ℝ) (b : ℕ → ℝ) (g : ℝ → ℝ)
    (ha : ∀ k n, 0≤a k n)
    (hs : ∀ k x, 0<x → x<1 → HasSum (fun n ↦ a k n*x^n) (G k x))
    (hl : ∀ x, 0<x → x<1 → Tendsto (fun k ↦ G k x) (↑ETMean.UF : Filter ℕ) (𝓝 (g x)))
    (hb : ∀ x, 0<x → x<1 → HasSum (fun n ↦ b n*x^n) (g x)) (n : ℕ) :
    Tendsto (fun k ↦ a k n) (↑ETMean.UF : Filter ℕ) (𝓝 (b n)) := by
  let l : Filter ℕ := ETMean.UF
  let R : ℝ := 3/4
  let B := g R+1
  have hR : 0<R := by norm_num [R]
  have hR' : R<1 := by norm_num [R]
  have hB : ∀ᶠ k in l, ∀ j, a k j*R^j ≤ B := by
    filter_upwards [(hl R hR hR').eventually_lt_const (show g R<B by dsimp [B]; linarith)] with k hk
    intro j
    have h := hs k R hR hR'
    exact (h.summable.le_tsum j (fun j _ ↦ mul_nonneg (ha k j) (pow_pos hR j).le)).trans (h.tsum_eq.trans_le hk.le)
  let c j := ETMean.limU (fun k ↦ a k j)
  have hc (j : ℕ) : Tendsto (fun k ↦ a k j) l (𝓝 (c j)) := uf_limit
    (B:=B/R^j) (hB.mono (fun k hk ↦ by rw [abs_of_nonneg (ha k j)]; exact (le_div_iff₀ (pow_pos hR j)).mpr (hk j)))
  have hc0 (j : ℕ) : 0≤c j := ge_of_tendsto (hc j) (.of_forall fun k ↦ ha k j)
  have hsum (x : ℝ) (hx : 0<x) (hx' : x<R) : HasSum (fun j ↦ c j*x^j) (g x) := by
    have hratio := (div_lt_one hR).mpr hx'
    have bound := (summable_geometric_of_lt_one (div_nonneg hx.le hR.le) hratio).mul_left B
    have hd : ∀ᶠ k in l, ∀ j, ‖a k j*x^j‖ ≤ B*(x/R)^j := by
      filter_upwards [hB] with k hk j
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha k j) (pow_pos hx j).le),div_pow]
      calc
        _ = (a k j*R^j)*(x^j/R^j) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hk j) (by positivity)
    have hm := tendsto_tsum_of_dominated_convergence bound (fun j ↦ (hc j).mul_const (x^j)) hd
    have ht : (∑' j, c j*x^j) = g x := tendsto_nhds_unique hm <|
      (hl x hx (hx'.trans hR')).congr (fun k ↦ (hs k x hx (hx'.trans hR')).tsum_eq.symm)
    rw [← ht]
    apply Summable.hasSum
    exact bound.of_norm_bounded fun j ↦ le_of_tendsto ((hc j).mul_const (x^j) |>.norm) (hd.mono fun k hk ↦ hk j)
  have hcb := unique_pos (a:=c) (b:=b) (R:=1/2) (by norm_num)
    (hsum _ (by norm_num) (by norm_num [R])).summable (hb _ (by norm_num) (by norm_num)).summable
    (fun x hx hx' ↦ ⟨g x,hsum x hx (hx'.trans (by norm_num [R])),hb x hx (hx'.trans (by norm_num))⟩)
  simpa only [← hcb] using hc n

end ETPower
