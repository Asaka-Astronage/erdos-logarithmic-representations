module

public import TheoremL

@[expose] public section

open Finset
open scoped Pointwise BigOperators
namespace OrderThree
noncomputable section

/-- 和が n の順序付き三組。各成分で同じ点を繰り返し使える。 -/
def triples (A B C : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (B ×ˢ C)).filter fun t ↦ t.1 + t.2.1 + t.2.2 = n

@[simp] theorem mem_triples {A B C : Finset ℕ} {n x y z : ℕ} :
    (x,y,z) ∈ triples A B C n ↔ x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ x+y+z=n := by
  simp [triples, and_left_comm, and_comm]

/-- 一新点を固定して、残った二旧点の順序付き表現数を重みとして足す。 -/
theorem two_old_identity (P U : Finset ℕ) (n : ℕ) :
    (triples P P U n).card =
      ∑ z ∈ U.filter (· ≤ n), LogBound.natReps P P (n-z) := by
  classical
  let f : ℕ × ℕ × ℕ → ℕ := fun t ↦ t.2.2
  have maps : ∀ t ∈ triples P P U n, f t ∈ U.filter (· ≤ n) := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨_,_,hz,he⟩ := mem_triples.mp ht
    exact mem_filter.mpr ⟨hz,by dsimp [f]; omega⟩
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hzu,hzn⟩ := mem_filter.mp hz
  let g : ℕ → ℕ × ℕ × ℕ := fun x ↦ (x,(n-z)-x,z)
  have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have eq : ((triples P P U n).filter fun t ↦ f t = z) =
      (LogBound.natSummands P P (n-z)).image g := by
    ext ⟨x,y,w⟩
    constructor
    · intro ht
      obtain ⟨h,wz⟩ := mem_filter.mp ht
      obtain ⟨hx,hy,_,he⟩ := mem_triples.mp h
      change w = z at wz
      subst w
      have hh : n-z-x=y := by omega
      exact mem_image.mpr ⟨x,LogBound.mem_natSummands.mpr
        ⟨hx,by omega,hh.symm ▸ hy⟩,by simp [g,hh]⟩
    · intro ht
      obtain ⟨a,ha,he⟩ := mem_image.mp ht
      obtain ⟨hp,hle,hp'⟩ := LogBound.mem_natSummands.mp ha
      rw [← he]
      exact mem_filter.mpr ⟨mem_triples.mpr ⟨hp,hp',hzu,by omega⟩,rfl⟩
  rw [eq, card_image_of_injective _ hg]
  rfl

/-- 段の重なりを許し、各座標が新段か旧段かの七通りを含める。 -/
def atStage (P U : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  triples U U U n ∪ triples P U U n ∪ triples U P U n ∪ triples U U P n ∪
    triples P P U n ∪ triples P U P n ∪ triples U P P n

def pieces (P U : Finset ℕ) (n : ℕ) : ℕ :=
  (triples U U U n).card + (triples P U U n).card + (triples U P U n).card +
  (triples U U P n).card + (triples P P U n).card + (triples P U P n).card +
  (triples U P P n).card

theorem stage_le (P U : Finset ℕ) (n : ℕ) :
    (atStage P U n).card ≤ pieces P U n := by
  unfold atStage pieces
  repeat' apply (card_union_le ..).trans
  repeat' first | exact le_rfl | apply Nat.add_le_add_right | apply (card_union_le ..).trans

def cut (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (· ∈ S)

@[simp] theorem mem_cut {S : Set ℕ} {n x : ℕ} : x ∈ cut S n ↔ x ≤ n ∧ x ∈ S := by
  classical
  simp [cut]

def ordered (S : Set ℕ) (n : ℕ) := triples (cut S n) (cut S n) (cut S n) n

private theorem charge_one {T : ℕ → Finset ℕ} {i j l n x y z : ℕ}
    (hx : x ∈ T i) (hy : y ∈ T j) (hz : z ∈ T l) (hs : x+y+z=n) :
    (x,y,z) ∈ atStage (LogBound.past T (max i (max j l))) (T (max i (max j l))) n := by
  let k := max i (max j l)
  have past_mem {a t : ℕ} (hm : a ∈ T t) (hlt : t < k) : a ∈ LogBound.past T k :=
    mem_biUnion.mpr ⟨t,mem_range.mpr hlt,hm⟩
  have classify {a t : ℕ} (hm : a ∈ T t) (hle : t ≤ k) :
      a ∈ T k ∨ a ∈ LogBound.past T k := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact Or.inr (past_mem hm h)
    · exact Or.inl hm
  have ix : i ≤ k := by dsimp [k]; omega
  have jx : j ≤ k := by dsimp [k]; omega
  have lx : l ≤ k := by dsimp [k]; omega
  have new_mem : x ∈ T k ∨ y ∈ T k ∨ z ∈ T k := by
    have ha : i = k ∨ j = k ∨ l = k := by dsimp [k]; omega
    rcases ha with h | h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (Or.inl (h ▸ hy))
    · exact Or.inr (Or.inr (h ▸ hz))
  change (x,y,z) ∈ atStage (LogBound.past T k) (T k) n
  simp only [atStage, mem_union, mem_triples]
  rcases new_mem with hx' | hy' | hz'
  · rcases classify hy jx with h | h <;> rcases classify hz lx with g | g <;> simp [hx', h, g, hs]
  · rcases classify hx ix with h | h <;> rcases classify hz lx with g | g <;> simp [hy', h, g, hs]
  · rcases classify hx ix with h | h <;> rcases classify hy jx with g | g <;> simp [hz', h, g, hs]

/-- 有限段の被覆・混合上界・有界重複の尺度を仮定する三項版の段合併。 -/
theorem union_of_stages (T : ℕ → Finset ℕ) (active : ℕ → Finset ℕ)
    (N R : ℕ) (C : ℝ) (hC : 0 < C)
    (cover : ∀ n ≥ N, ∃ k, (triples (T k) (T k) (T k) n).Nonempty)
    (loc : ∀ i j l x y z, x ∈ T i → y ∈ T j → z ∈ T l →
      max i (max j l) ∈ active (x+y+z))
    (overlap : ∀ n ≥ N, (active n).card ≤ R)
    (bounds : ∀ n ≥ N, ∀ k ∈ active n,
      (pieces (LogBound.past T k) (T k) n : ℝ) ≤ C * LogBound.growth n) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ max N 64,
      (ordered (LogBound.unionStages T) n).Nonempty ∧
        ((ordered (LogBound.unionStages T) n).card : ℝ) ≤ K * LogBound.growth n := by
  classical
  let S := LogBound.unionStages T
  refine ⟨(R+1 : ℝ)*C,by positivity,?_⟩
  intro n hn
  have hN : N ≤ n := by omega
  have hpos := (LogBound.growth_bounds (by omega : 64 ≤ n) (le_refl n)).1
  constructor
  · obtain ⟨k,t,ht⟩ := cover n hN
    obtain ⟨x,y,z⟩ := t
    obtain ⟨hx,hy,hz,hs⟩ := mem_triples.mp ht
    exact ⟨(x,y,z),mem_triples.mpr
      ⟨mem_cut.mpr ⟨by omega,⟨k,hx⟩⟩, mem_cut.mpr ⟨by omega,⟨k,hy⟩⟩,
       mem_cut.mpr ⟨by omega,⟨k,hz⟩⟩,hs⟩⟩
  · let F := fun k ↦ atStage (LogBound.past T k) (T k) n
    have sub : ordered S n ⊆ (active n).biUnion F := by
      rintro ⟨x,y,z⟩ ht
      obtain ⟨hx,hy,hz,hs⟩ := mem_triples.mp ht
      obtain ⟨_,i,hi⟩ := mem_cut.mp hx
      obtain ⟨_,j,hj⟩ := mem_cut.mp hy
      obtain ⟨_,l,hl⟩ := mem_cut.mp hz
      exact mem_biUnion.mpr ⟨_,hs ▸ loc i j l x y z hi hj hl,charge_one hi hj hl hs⟩
    have count := (card_le_card sub).trans (Finset.card_biUnion_le)
    have realcount : ((ordered S n).card : ℝ) ≤ ∑ k ∈ active n, ((F k).card : ℝ) := by
      exact_mod_cast count
    calc
      _ ≤ ∑ k ∈ active n, ((F k).card : ℝ) := realcount
      _ ≤ ∑ _k ∈ active n, C * LogBound.growth n := by
        apply sum_le_sum
        intro k hk
        exact (show ((F k).card : ℝ) ≤ pieces (LogBound.past T k) (T k) n by
          exact_mod_cast stage_le (LogBound.past T k) (T k) n).trans (bounds n hN k hk)
      _ = ((active n).card : ℝ) * (C * LogBound.growth n) := by simp
      _ ≤ (R+1 : ℝ)*C*LogBound.growth n := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have H : ((active n).card : ℝ) ≤ R := by exact_mod_cast overlap n hN
        linarith

/-- 幾何増大する段のうち一つの整数に寄与するものは定数個。 -/
private theorem overlap_count (M : ℕ → ℕ) (R n : ℕ) (h0 : 0 < M 0)
    (twice : ∀ k, 2*M k ≤ M (k+1)) :
    ((range (n+1)).filter fun k ↦ M k ≤ n ∧ n < R*M k).card ≤ R := by
  classical
  have pos (k : ℕ) : 0 < M k := by
    induction k with
    | zero => exact h0
    | succ k ih => have := twice k; omega
  have sm : StrictMono M := strictMono_nat_of_lt_succ (fun k ↦ by
    have := twice k; have := pos k; omega)
  let A := (range (n+1)).filter fun k ↦ M k ≤ n ∧ n < R*M k
  change A.card ≤ R
  by_cases hn : A.Nonempty
  · let m := A.min' hn
    have hm := (mem_filter.mp (A.min'_mem hn)).2.2
    have lower (i : ℕ) : (i+1)*M m ≤ M (m+i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        calc
          _ = M m + (i+1)*M m := by ring
          _ ≤ M (m+i) + M (m+i) := Nat.add_le_add (sm.monotone (by omega)) ih
          _ ≤ M (m+(i+1)) := by simpa [two_mul,Nat.add_assoc] using twice (m+i)
    rw [← card_range R]
    apply card_le_card_of_injOn (fun k ↦ k-m)
    · intro k hk
      have hmk := A.min'_le k hk
      have hl := lower (k-m)
      rw [Nat.add_sub_of_le hmk] at hl
      exact mem_range.mpr (Nat.lt_of_mul_lt_mul_right ((hl.trans (mem_filter.mp hk).2.1).trans_lt hm)).le
    · intro i hi j hj he
      have := A.min'_le i hi
      have := A.min'_le j hj
      change i-m=j-m at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- 各有限段の所在・被覆・表現数上界だけを仮定した正整数上の三項版。 -/
theorem from_finite_blocks (T : ℕ → Finset ℕ) (M : ℕ → ℕ) (B H : ℕ) (C : ℝ)
    (m0 : 64 ≤ M 0) (posB : 0 < B) (hC : 0 < C)
    (twice : ∀ k, 2*M k ≤ M (k+1))
    (position : ∀ k x, x ∈ T k → M k ≤ x ∧ x ≤ H*M k)
    (cover : ∀ k n, B*M k ≤ n → n < B*M (k+1) →
      (triples (T k) (T k) (T k) n).Nonempty)
    (cap : ∀ k n, (pieces (LogBound.past T k) (T k) n : ℝ) ≤ C * LogBound.growth (M k)) :
    ∃ S : Set ℕ, 0 ∉ S ∧ ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (ordered S n).Nonempty ∧
        ((ordered S n).card : ℝ) ≤ K * (Real.log n / Real.log (Real.log n)) := by
  classical
  have pos (k : ℕ) : 0 < M k := by
    induction k with
    | zero => omega
    | succ k ih => have := twice k; omega
  have sm : StrictMono M := strictMono_nat_of_lt_succ (fun k ↦ by
    have := twice k; have := pos k; omega)
  let R := 3*H+1
  let active := fun n ↦ (range (n+1)).filter fun k ↦ M k ≤ n ∧ n < R*M k
  have covers n (hn : B*M 0 ≤ n) : ∃ k, (triples (T k) (T k) (T k) n).Nonempty := by
    have ex : ∃ k, n < B*M k := by
      refine ⟨n+1,?_⟩
      have hmin : n+1 ≤ M (n+1) := sm.id_le _
      have hh := Nat.mul_le_mul_right (M (n+1)) (show 1 ≤ B by omega)
      simp only [one_mul] at hh
      omega
    let j := Nat.find ex
    have hj : n < B*M j := Nat.find_spec ex
    have hne : j ≠ 0 := fun h ↦ (hn.not_gt (h ▸ hj))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact ⟨k,cover k n (le_of_not_gt (Nat.find_min ex (show k < j by omega))) (by simpa only [hk] using hj)⟩
  have loc i j l x y z (hx : x ∈ T i) (hy : y ∈ T j) (hz : z ∈ T l) :
      max i (max j l) ∈ active (x+y+z) := by
    let k := max i (max j l)
    have ik : i ≤ k := by dsimp [k]; omega
    have jk : j ≤ k := by dsimp [k]; omega
    have lk : l ≤ k := by dsimp [k]; omega
    have low : M k ≤ x+y+z := by
      have := (position i x hx).1
      have := (position j y hy).1
      have := (position l z hz).1
      have hk : k=i ∨ k=j ∨ k=l := by dsimp [k]; omega
      rcases hk with eq | eq | eq <;> rw [eq] <;> omega
    have h1 := (position i x hx).2.trans (Nat.mul_le_mul_left H (sm.monotone ik))
    have h2 := (position j y hy).2.trans (Nat.mul_le_mul_left H (sm.monotone jk))
    have h3 := (position l z hz).2.trans (Nat.mul_le_mul_left H (sm.monotone lk))
    have hi : x+y+z < R*M k := by
      dsimp [R]; rw [Nat.add_mul,one_mul,Nat.mul_assoc]
      have := pos k
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (by have h : k ≤ M k := sm.id_le _; omega),low,hi⟩
  have bounds n (_hn : B*M 0 ≤ n) k (hk : k ∈ active n) :
      (pieces (LogBound.past T k) (T k) n : ℝ) ≤ C * LogBound.growth n := by
    have large := m0.trans (sm.monotone (Nat.zero_le k))
    exact (cap k n).trans (mul_le_mul_of_nonneg_left
      (LogBound.growth_bounds large (mem_filter.mp hk).2.1).2 hC.le)
  obtain ⟨K, hK, alln⟩ := union_of_stages T active (B*M 0) R C hC covers loc
    (fun n _ ↦ overlap_count M R n (pos 0) twice) bounds
  refine ⟨LogBound.unionStages T,?_,K,hK,max (B*M 0) 64,alln⟩
  rintro ⟨k,hk⟩
  have := (position k 0 hk).1
  have := pos k
  omega

/-- 第1・第3冪和が零なら一項が零になり、第2冪和の半分は平方。 -/
theorem moment_hole {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {d : K} (hn : ∀ t : K, t^2 ≠ d) :
    ¬ ∃ x y z : K, x+y+z=0 ∧ x^2+y^2+z^2=2*d ∧ x^3+y^3+z^3=0 := by
  rintro ⟨x,y,z,hs,hq,hc⟩
  have he : z = -(x+y) := by linear_combination hs
  subst z
  have hp : (3:K) * (x*y*(x+y)) = 0 := by linear_combination -hc
  have hxy := (mul_eq_zero.mp hp).resolve_left h3
  rcases mul_eq_zero.mp hxy with h | h
  · rcases mul_eq_zero.mp h with hx | hy
    · subst x
      apply hn y
      apply (mul_left_cancel₀ h2)
      linear_combination hq
    · subst y
      apply hn x
      apply (mul_left_cancel₀ h2)
      linear_combination hq
  · have hh : y = -x := by linear_combination h
    subst y
    apply hn x
    apply (mul_left_cancel₀ h2)
    linear_combination hq

/-- F₁₃ の重み 1,2,3 の曲線の全パラメータの標準代表。 -/
def weighted13 : List (ℕ × ℕ × ℕ) := do
  let w ← [1,2,3]
  let t ← List.range 13
  pure ((w*t)%13, (w*t^2)%13, (w*t^3)%13)

/-- 左二点を決めると第三点は一意。全剰余についての有限証明書。 -/
theorem weighted13_hole :
    ∀ a ∈ weighted13, ∀ b ∈ weighted13,
      ((38 - a.1 - b.1)%13, (28 - a.2.1 - b.2.1)%13,
       (27 - a.2.2 - b.2.2)%13) ∉ weighted13 := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 3000000 in
  decide

#print axioms moment_hole
#print axioms weighted13_hole
#print axioms two_old_identity
#print axioms union_of_stages
#print axioms from_finite_blocks
end
end OrderThree
