module

public import DiscFamily

@[expose] public section
open ETJets ETDisc Filter Finset Set
open scoped Topology
noncomputable section
namespace ETEnergy
variable {Ω : Type*} [TopologicalSpace Ω]

lemma state_mono (S : State Ω) {f g : Test Ω} (h : ∀ y, f y ≤ g y) : S.E f ≤ S.E g := by
  have hp := S.pos (g-f) (fun y ↦ sub_nonneg.mpr (h y))
  rwa [map_sub,sub_nonneg] at hp

lemma series_tail {a : ℕ → ℝ} {x R V W : ℝ} (ha : ∀ i, 0≤a i) (hx : 0<x) (hR : x<R)
    (hs : HasSum (fun i ↦ a i*x^i) V) (hs' : HasSum (fun i ↦ a i*R^i) W) (N : ℕ) :
    0 ≤ V-∑ i ∈ range N, a i*x^i ∧ V-∑ i ∈ range N, a i*x^i ≤ (x/R)^N*W := by
  have hr := hx.trans hR
  have he := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at he
  rw [← he,add_sub_cancel_left]
  constructor
  · exact tsum_nonneg fun i ↦ mul_nonneg (ha _) (pow_pos hx _).le
  · have hp := hs'.summable.sum_add_tsum_nat_add N
    rw [hs'.tsum_eq] at hp
    have h₁ := (summable_nat_add_iff N).2 hs.summable
    have h₂ := ((summable_nat_add_iff N).2 hs'.summable).mul_left ((x/R)^N)
    calc
      _ ≤ ∑' i : ℕ, (x/R)^N * (a (i+N)*R^(i+N)) := h₁.tsum_le_tsum (fun i ↦ by
            rw [pow_add,pow_add,div_pow]
            have ee : x^N/R^N*(a (i+N)*(R^i*R^N)) = (a (i+N)*x^N)*R^i := by field_simp
            rw [ee]
            calc _ = (a (i+N)*x^N)*x^i := by ring
                 _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hR.le i) (mul_nonneg (ha _) (pow_pos hx N).le)) h₂
      _ ≤ _ := by
        rw [tsum_mul_left]
        apply mul_le_mul_of_nonneg_left _ (pow_pos (div_pos hx hr) N).le
        linarith only [hp,sum_nonneg (s:=range N) (f:=fun i ↦ a i*R^i) (fun i _ ↦ mul_nonneg (ha _) (pow_pos hr _).le)]

/-- A positive state can be interchanged with the auxiliary-radius energy series
by comparison at just one larger radius. -/
lemma state_series (S : State Ω) (a : ℕ → Test Ω) (v w : Test Ω) {x R : ℝ} (hx : 0<x) (hR : x<R)
    (ha : ∀ i y, 0≤a i y) (hs : ∀ y, HasSum (fun i ↦ a i y*x^i) (v y))
    (hs' : ∀ y, HasSum (fun i ↦ a i y*R^i) (w y)) :
    HasSum (fun i ↦ S.E (a i)*x^i) (S.E v) := by
  have hbound (N : ℕ) : 0≤S.E v-∑ i ∈ range N, S.E (a i)*x^i ∧
      S.E v-∑ i ∈ range N, S.E (a i)*x^i ≤ (x/R)^N*S.E w := by
    let p : Test Ω := ∑ i ∈ range N, x^i • a i
    have ep (y : Ω) : p y=∑ i ∈ range N, a i y*x^i := by simp [p,smul_eq_mul,mul_comm]
    have eS : S.E p = ∑ i ∈ range N, S.E (a i)*x^i := by simp [p,smul_eq_mul,mul_comm]
    have h₁ := S.pos (v-p) (fun y ↦ by change 0≤v y-p y; rw [ep]; exact (series_tail (fun i ↦ ha i y) hx hR (hs y) (hs' y) N).1)
    have h₂ := state_mono S (f:=v-p) (g:=(x/R)^N • w) (fun y ↦ by
      change v y-p y ≤ (x/R)^N*w y
      rw [ep]; exact (series_tail (fun i ↦ ha i y) hx hR (hs y) (hs' y) N).2)
    simpa [map_sub,eS,smul_eq_mul] using And.intro h₁ h₂
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ mul_nonneg (S.pos _ (ha i)) (pow_pos hx i).le) _).2
  have hz : Tendsto (fun n : ℕ ↦ (x/R)^n*S.E w) atTop (𝓝 0) := by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hx (hx.trans hR)).le ((div_lt_one (hx.trans hR)).mpr hR)).mul_const (S.E w)
  have hh := squeeze_zero (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2) hz
  convert (tendsto_const_nhds (x:=S.E v)).sub hh using 1
  · funext n; ring
  · ring

end ETEnergy
