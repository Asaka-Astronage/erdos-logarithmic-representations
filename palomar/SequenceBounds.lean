module

public import StageSequence

@[expose] public section

namespace LogBound
open Finset Filter Real
open scoped Pointwise
noncomputable section

def scale (p : ℕ → ℕ) (k : ℕ) := (p k)^32
def radius := 2*(height+2)
def active (p : ℕ → ℕ) (n : ℕ) :=
  (range (n+1)).filter fun k ↦ scale p k ≤ n ∧ n < radius*scale p k

def unionStages (T : ℕ → Finset ℕ) : Set ℕ := {a | ∃ k, a ∈ T k}

variable {p : ℕ → ℕ} {T : ℕ → Finset ℕ} {C : ℝ} (seq : Sequence p T C)
include seq

theorem scale_pos (k : ℕ) : 0 < scale p k := by
  have := seq.large k
  exact pow_pos (by omega) _

theorem scale_double (k : ℕ) : 2*scale p k ≤ scale p (k+1) := by
  calc
    _ ≤ (2*p k)^32 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^32)
    _ ≤ _ := Nat.pow_le_pow_left (seq.ratio k).1 _

theorem scale_strict : StrictMono (scale p) := strictMono_nat_of_lt_succ (fun k ↦ by
  have := scale_double seq k
  have := scale_pos seq k
  omega)

theorem scale_upper (k : ℕ) : 3*scale p (k+1) ≤ (2*height+3)*scale p k := by
  have h := Nat.pow_le_pow_left (seq.ratio k).2 32
  rw [mul_pow] at h
  exact (Nat.mul_le_mul_left 3 h).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 3*8^32 ≤ 2*height+3))

theorem union_covers (n : ℕ) (hn : 3*scale p 0 ≤ n) : n ∈ unionStages T + unionStages T := by
  classical
  have ex : ∃ k, n < 3*scale p k :=
    ⟨n+1,by have hh := (scale_strict seq).id_le (n+1); change n+1 ≤ _ at hh; omega⟩
  let j := Nat.find ex
  have hj : n < 3*scale p j := Nat.find_spec ex
  have jp : j ≠ 0 := fun h ↦ (hn.not_gt (h ▸ hj))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero jp
  have hklo : 3*scale p k ≤ n := le_of_not_gt (Nat.find_min ex (show k < j by omega))
  have hkhi : n < (2*height+3)*scale p k := (hk ▸ hj).trans_le (scale_upper seq k)
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp ((seq.stage k).cover n hklo hkhi)
  exact Set.mem_add.mpr ⟨a,⟨k,ha⟩,b,⟨k,hb⟩,he⟩

theorem past_lt {k a : ℕ} (ha : a ∈ past T k) : a < (height+2)*scale p k := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp ha
  apply ((seq.stage i).loc a hh).2.trans_le
  exact Nat.mul_le_mul_left _ ((scale_strict seq).monotone (mem_range.mp hi).le)

theorem active_of_stage {k a b : ℕ} (ha : a ∈ T k) (hb : b ∈ past T k ∪ T k) :
    k ∈ active p (a+b) := by
  obtain ⟨hlo,hhi⟩ := (seq.stage k).loc a ha
  change scale p k ≤ a at hlo
  change a < (height+2)*scale p k at hhi
  have hb' : b < (height+2)*scale p k :=
    (mem_union.mp hb).elim (past_lt seq) (fun h ↦ ((seq.stage k).loc b h).2)
  have hk : k ≤ scale p k := (scale_strict seq).id_le k
  apply mem_filter.mpr
  simp only [mem_range,radius,Nat.mul_assoc]
  omega

theorem active_card (n : ℕ) : (active p n).card ≤ radius := by
  classical
  by_cases hn : (active p n).Nonempty
  · let m := (active p n).min' hn
    have hm := mem_filter.mp ((active p n).min'_mem hn)
    have shift (j : ℕ) : (j+1)*scale p m ≤ scale p (m+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := (scale_strict seq).monotone (Nat.le_add_right m j)
        calc
          _ = scale p m + (j+1)*scale p m := by ring
          _ ≤ scale p (m+j)+scale p (m+j) := Nat.add_le_add hj ih
          _ ≤ _ := by simpa [two_mul,Nat.add_assoc] using scale_double seq (m+j)
    rw [← card_range radius]
    apply card_le_card_of_injOn (fun k ↦ k-m)
    · intro k hk
      have hmk : m ≤ k := (active p n).min'_le k hk
      have hsub := shift (k-m)
      rw [Nat.add_sub_of_le hmk] at hsub
      have hlt := (hsub.trans (mem_filter.mp hk).2.1).trans_lt hm.2.2
      exact mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt).le
    · intro k hk j hj he
      have h1 : m ≤ k := (active p n).min'_le k hk
      have h2 : m ≤ j := (active p n).min'_le j hj
      change k-m = j-m at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

omit seq

/-- On the scales used here, log x / log log x is increasing and at least one. -/
theorem growth_bounds {m n : ℕ} (hm : 64 ≤ m) (hmn : m ≤ n) :
    1 ≤ growth n ∧ growth m ≤ growth n := by
  have hm0 : 0 < (m:ℝ) := by positivity
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have e3 : exp 3 < (64:ℝ) := calc
    exp 3 = (exp 1)^3 := by simp
    _ < 3^3 := by gcongr; exact exp_one_lt_three
    _ < _ := by norm_num
  have hlo : exp 1 ≤ log (m:ℝ) := exp_one_lt_three.le.trans
    ((le_log_iff_exp_le hm0).mpr (e3.le.trans (by exact_mod_cast hm)))
  have hle := Real.log_le_log hm0 hmnR
  have mPos : 0 < log (m:ℝ) := (exp_pos 1).trans_le hlo
  have nPos := mPos.trans_le hle
  have logm : 0 < log (log (m:ℝ)) := log_pos ((one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le hlo)
  have logn := logm.trans_le (log_le_log mPos hle)
  have hanti := log_div_self_antitoneOn hlo (hlo.trans hle) hle
  exact ⟨(one_le_div logn).mpr (log_le_self nPos.le),
    (div_le_div_iff₀ logm logn).mpr (by
      have hh := (div_le_div_iff₀ nPos mPos).mp hanti
      linarith only [hh])⟩

#print axioms union_covers
#print axioms active_card
#print axioms growth_bounds
end
end LogBound
