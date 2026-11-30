module

public import Hardy

@[expose] public section
open ET749 ETHardy Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace ETEval

lemma cs_radial {w : ℕ → ℝ} {E V r : ℝ} (he : HasSum (fun n ↦ w n^2) E)
    (hv : HasSum (fun n ↦ w n*r^n) V) (hr : 0≤r) (hr' : r<1) :
    (1-r^2)*V^2 ≤ E := by
  let c := (1-r^2)*V
  have hh : r^2<1 := pow_lt_one₀ hr hr' (by decide)
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r) hh
  have hp := (he.sub (hv.mul_left (2*c))).add (hg.mul_left (c^2))
  have hpos : 0 ≤ E-2*c*V+c^2*(1-r^2)⁻¹ := hp.nonneg (fun n ↦ by
    change 0 ≤ w n^2 - 2*c*(w n*r^n)+c^2*(r^2)^n
    rw [pow_right_comm r 2 n]
    nlinarith only [sq_nonneg (w n - c*r^n)])
  have hn : 1-r^2 ≠ 0 := (sub_pos.mpr hh).ne'
  dsimp [c] at hpos
  have heq : ((1-r^2)*V)^2*(1-r^2)⁻¹ = (1-r^2)*V^2 := by field_simp
  rw [heq] at hpos
  linarith

def dcoef (H : ℕ) (n : ℕ) : ℝ := if n<H then (H:ℝ)⁻¹ else 0
def det (H : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range H, (H:ℂ)⁻¹*z^j
def detR (H : ℕ) (r : ℝ) : ℝ := ∑ j ∈ range H, (H:ℝ)⁻¹*r^j

lemma det_series (H : ℕ) (z : ℂ) : HasSum (fun n ↦ (dcoef H n:ℂ)*z^n) (det H z) := by
  have eq : det H z = ∑ n ∈ range H, (dcoef H n:ℂ)*z^n :=
    sum_congr rfl fun n hn ↦ by simp [dcoef,mem_range.mp hn]
  rw [eq]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [dcoef,show ¬n<H by simpa using hn]

lemma det_real (H : ℕ) (r : ℝ) : det H (r:ℂ) = (detR H r:ℂ) := by simp [det,detR]

def detect (H : ℕ) : C(Torus,ℂ) :=
  ⟨fun x ↦ det H (phase x), by unfold det; have hp : Continuous phase := (fourier 1).continuous; fun_prop⟩

lemma det_norm_le (H : ℕ) (x : Torus) : ‖detect H x‖ ≤ 1 := by
  change ‖∑ j ∈ range H, (H:ℂ)⁻¹*phase x^j‖≤1
  apply (norm_sum_le ..).trans
  simp only [norm_mul,norm_inv,norm_pow,norm_phase,one_pow,mul_one,Complex.norm_natCast,
    sum_const,card_range,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos H with rfl|h
  · norm_num
  · exact le_of_eq (mul_inv_cancel₀ (by positivity))

lemma det_energy (H : ℕ) : (∫ x : Torus, ‖detect H x‖^2 ∂haar) = (H:ℝ)⁻¹ := by
  have h := circle_parseval (detect H) (fun n ↦ (dcoef H n:ℂ)) (fun x ↦ det_series H _)
  rw [← h.tsum_eq,tsum_eq_sum (s:=range H) (fun n hn ↦ by simp [dcoef,show ¬n<H by simpa using hn])]
  rw [sum_congr rfl (g:=fun _ ↦ ((H:ℝ)⁻¹)^2) (by intro n hn; simp [dcoef,mem_range.mp hn,Real.norm_eq_abs])]
  simp only [sum_const,card_range,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos H with rfl|h
  · norm_num
  · field_simp

def mask (H : ℕ) : C(Torus,ℝ) := ⟨fun x ↦ 1-‖detect H x‖^2,by fun_prop⟩

lemma mask_range (H : ℕ) (x : Torus) : 0≤ mask H x ∧ mask H x ≤1 := by
  change 0 ≤ 1-‖detect H x‖^2 ∧ _
  change _ ∧ 1-‖detect H x‖^2 ≤ 1
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (det_norm_le H x))
  · linarith [sq_nonneg ‖detect H x‖]

end ETEval
