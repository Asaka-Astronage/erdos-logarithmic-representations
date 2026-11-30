module

public import Evaluation

@[expose] public section
open ET749 ETHardy ETEval Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace ETProjection

def convR (a b : ℕ → ℝ) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1 * b p.2

lemma multiply {a b : ℕ → ℝ} {z P Q : ℂ}
    (hP : HasSum (fun n ↦ (a n:ℂ)*z^n) P) (hQ : HasSum (fun n ↦ (b n:ℂ)*z^n) Q) :
    HasSum (fun n ↦ (convR a b n:ℂ) * z^n) (P*Q) := by
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hP.summable.norm hQ.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.summable.norm hQ.summable.norm,
    hP.tsum_eq,hQ.tsum_eq] at h
  convert h using 1
  funext n
  simp only [convR,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  apply sum_congr rfl; intro p hp
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp,pow_add]
  ring

def signal (v : ℕ → ℝ) (hv : Bdd v) (r : ℝ) (hr : 0 ≤ r) (hr' : r<1) : C(Torus,ℂ) :=
  ⟨_, continuous_gen_circle hv hr hr'⟩

lemma signal_coeff {v : ℕ → ℝ} (hv : Bdd v) {r : ℝ} (hr : 0≤r) (hr' : r<1)
    (z : ℂ) (hz : ‖(r:ℂ)*z‖<1) : HasSum (fun n ↦ ((v n*r^n:ℝ):ℂ)*z^n) (gen v ((r:ℂ)*z)) := by
  simpa [gen,mul_pow,mul_assoc] using (sum_norm_gen hv hz).of_norm.hasSum

lemma filtered_lower (H : ℕ) {v : ℕ → ℝ} (hv : Bdd v) {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    (1-r^2)*(detR H r * mass v (r^2))^2 ≤ ∫ x : Torus, ‖detect H x * gen v (r*phase x)‖^2 ∂haar := by
  let b n := v n*r^n
  let w := convR (dcoef H) b
  let F := detect H * signal v hv r hr hr'
  have he : HasSum (fun n ↦ w n^2) (∫ x, ‖F x‖^2 ∂haar) := by
    have h := circle_parseval F (fun n ↦ (w n:ℂ)) (fun x ↦ multiply (det_series H _) (signal_coeff hv hr hr' (phase x)
      (by simpa [norm_mul,norm_phase,Real.norm_eq_abs,abs_of_nonneg hr] using hr')))
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hV := multiply (det_series H (r:ℂ)) (signal_coeff hv hr hr' (r:ℂ) (by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0<1+r by linarith)]))
  rw [det_real,← Complex.ofReal_mul,← sq,gen_real,← Complex.ofReal_mul] at hV
  have hv' : HasSum (fun n ↦ w n*r^n) (detR H r*mass v (r^2)) := by
    rw [← Complex.hasSum_ofReal]
    simpa [w,b] using hV
  exact cs_radial he hv' hr hr'

end ETProjection
