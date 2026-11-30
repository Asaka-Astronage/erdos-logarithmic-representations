module

public import Abel

@[expose] public section

open Finset Filter
open scoped Topology Pointwise
noncomputable section
namespace ET749
open Classical in
def diag (A : Set ℕ) (n : ℕ) : ℝ := if 2 ∣ n then ind A (n/2) else 0

def level (A : Set ℕ) (j n : ℕ) : ℝ := if r A n = j then 1 else 0

def early (N n : ℕ) : ℝ := if n < N then 1 else 0

lemma r_pos_iff (A : Set ℕ) (n : ℕ) : 0 < r A n ↔ n ∈ A+A := by
  classical
  simp only [r,card_pos,Finset.Nonempty,mem_filter,HasAntidiagonal.mem_antidiagonal,
    Set.mem_add, Prod.exists]
  grind

lemma even_r_of_no_diag {A : Set ℕ} {n : ℕ} (h : diag A n = 0) : Even (r A n) := by
  classical
  let S := (antidiagonal n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A
  have hne {p : ℕ × ℕ} (hp : p ∈ S) : p.1 ≠ p.2 := by
    rcases p with ⟨a,b⟩
    intro he
    obtain rfl : a = b := he
    obtain ⟨hs,ha,_⟩ := mem_filter.mp hp
    have hn := HasAntidiagonal.mem_antidiagonal.mp hs
    have hn' : n = 2*a := by omega
    simp [diag,ind,hn',ha] at h
  have hswap {p : ℕ × ℕ} (hp : p ∈ S) : p.swap ∈ S := by
    rcases p with ⟨a,b⟩
    simpa [S,add_comm,and_comm] using hp
  let L := S.filter fun p ↦ p.1 < p.2
  let R := S.filter fun p ↦ ¬p.1 < p.2
  have heq : L.card = R.card := by
    apply card_bij (fun p _ ↦ p.swap)
    · intro p hp
      obtain ⟨hs,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hswap hs,not_lt_of_ge hp.le⟩
    · intro p _ q _ he; exact Prod.swap_injective he
    · intro p hp
      obtain ⟨hs,hp⟩ := mem_filter.mp hp
      exact ⟨p.swap,mem_filter.mpr ⟨hswap hs, lt_of_le_of_ne (le_of_not_gt hp) (hne hs).symm⟩,
        Prod.swap_swap _⟩
  have hcard : L.card + R.card = r A n := S.card_filter_add_card_filter_not _
  exact ⟨L.card, by omega⟩

lemma diag_cases (A : Set ℕ) (n : ℕ) : diag A n = 0 ∨ diag A n = 1 := by
  classical
  by_cases hd : 2 ∣ n <;> by_cases hm : n/2 ∈ A <;> simp [diag,ind,hd,hm]

lemma level_le (A : Set ℕ) (j n : ℕ) : 0 ≤ level A j n ∧ level A j n ≤ 1 := by
  unfold level; split <;> norm_num

lemma level_bound (A : Set ℕ) {N : ℕ} (hN : ∀ n ≥ N, r A n ≤ 7)
    {K : ℝ} (hK : ∀ n, (r A n : ℝ) ≤ K) (n : ℕ) :
    (r A n : ℝ)^2 + 4 * level A 4 n ≤
      8*(r A n : ℝ) - 12 + 12*level A 0 n + (K^2+16)*(early N n + diag A n) := by
  have hr : 0 ≤ (r A n : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hr (hK n) 2
  have h4 := level_le A 4 n
  have h0 := level_le A 0 n
  rcases lt_or_ge n N with he | he
  · rw [early,ite_eq_left he]
    rcases diag_cases A n with hd | hd <;> rw [hd] <;> nlinarith
  rw [early,ite_eq_right (not_lt.mpr he),zero_add]
  rcases diag_cases A n with hd | hd
  · rw [hd,mul_zero,add_zero]
    obtain ⟨m,hm⟩ := even_r_of_no_diag hd
    have hm' : m ≤ 3 := by have := hN n he; omega
    interval_cases m <;> simp [level,hm] <;> norm_num
  · rw [hd,mul_one]; nlinarith

lemma bdd_r_of_tail {A : Set ℕ} {N : ℕ} (h : ∀ n ≥ N, r A n ≤ 7) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, (r A n : ℝ) ≤ K := by
  let M := ∑ n ∈ range N, r A n
  refine ⟨(M : ℝ)+7, by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hm : r A n ≤ M := single_le_sum (f := r A) (by simp) (mem_range.mpr hn)
    exact_mod_cast (show r A n ≤ M+7 by omega)
  · have hm := h n hn
    exact_mod_cast (show r A n ≤ M+7 by omega)

lemma mass_diag (A : Set ℕ) (t : ℝ) : mass (diag A) t = mass (ind A) (t^2) := by
  let f (n : ℕ) := diag A n * t^n
  have he : (∑' n : ℕ, f (2*n)) = ∑' n, f n := by
    apply Function.Injective.tsum_eq (g := fun n : ℕ ↦ 2*n) (by intro n m h; simpa using h)
    intro n hn
    by_contra hc
    have hd : ¬2 ∣ n := fun ⟨k,hk⟩ ↦ hc ⟨k,hk.symm⟩
    exact hn (by simp [f, diag,hd])
  change (∑' n, f n) = _
  rw [← he]
  simp [mass,f,diag,pow_mul]

lemma mass_early_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    mass (early N) t ≤ N := by
  unfold mass
  rw [tsum_eq_sum (s := range N) (fun n hn ↦ by simp [early, show ¬ n < N by simpa using hn])]
  calc
    _ ≤ ∑ _ ∈ range N, (1:ℝ) := sum_le_sum fun n hn ↦ by
      simpa [early,mem_range.mp hn] using pow_le_one₀ ht ht'.le (n := n)
    _ = _ := by simp

end ET749
