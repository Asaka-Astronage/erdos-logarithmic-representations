module

public import GramAlgebra

@[expose] public section
open Filter ETMean
open scoped Topology
noncomputable section
namespace ETJets
variable {Ω : Type*} [TopologicalSpace Ω]

lemma list_limit {α : Type*} {f : ℕ → α → ℝ} {g : α → ℝ} {l : Filter ℕ}
    (ts : List α) (h : ∀ p∈ts, Tendsto (fun n ↦ f n p) l (𝓝 (g p))) :
    Tendsto (fun n ↦ (ts.map (f n)).sum) l (𝓝 ((ts.map g).sum)) := by
  induction ts with
  | nil => simpa only [List.map_nil,List.sum_nil] using (tendsto_const_nhds (f:=l) (x:=(0:ℝ)))
  | cons x ts ih =>
    simpa only [List.map_cons,List.sum_cons] using (h x (by simp)).add (ih fun p hp ↦ h p (by simp [hp]))

lemma quad_limit {K : ℕ → Pt → Pt → ℝ} {P : Pt → Pt → ℝ} {l : Filter ℕ}
    (ts : List (Pt×Int))
    (h : ∀ p∈ts, ∀ q∈ts, Tendsto (fun k ↦ K k p.1 q.1) l (𝓝 (P p.1 q.1))) :
    Tendsto (fun k ↦ quad ts (K k)) l (𝓝 (quad ts P)) := by
  apply list_limit ts
  intro p hp
  apply list_limit ts
  intro q hq
  exact (h p hp q hq).const_mul _

lemma quad_scale (c : ℝ) (ts : List (Pt×Int)) (K : Pt → Pt → ℝ) :
    quad ts (fun p q ↦ c*K p q) = c*quad ts K := by
  rw [quad,quad,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨p,x⟩ _
  dsimp
  rw [mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨q,y⟩ _
  dsimp
  ring

def raw (S : State Ω) (a : ℕ → Wave Ω) (p q : Pt) :=
  S.inner (products a p) (products a q)

lemma raw_sort (S : State Ω) (a : ℕ → Wave Ω) (p q : Pt) :
    raw S a (sortedPt p) (sortedPt q) = raw S a p q := by
  have h (u : Pt) : products a (sortedPt u)=products a u := by
    rcases le_total u.1 u.2 with hl|hl <;> simp [products,sortedPt,hl,mul_comm]
  simp [raw,h]

lemma raw_sym (S : State Ω) (a : ℕ → Wave Ω) (p q : Pt) :
    raw S a q p=raw S a p q := congrArg S.E (pairing_sym ..)

lemma mix_raw (S : State Ω) (a : ℕ → Wave Ω) (p q : Pt) :
    S.inner (mixed a p) (mixed a q) = crossed (raw S a) p q := congrArg S.E (crossed_pairing ..)

theorem scaleTrace (s : ℝ) (K : Pt → Pt → ℝ) : tr (fun p q ↦ s*K p q) = s*tr K := by
  rw [tr,tr,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  dsimp
  rw [mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  dsimp
  ring

/-- A subprobability law on genuine complex waves. Only the indicated second, fourth,
and squared-coefficient limits are inputs. The fourth moments are scaled by s. -/
theorem forbid_law (S : ℕ → State Ω) (a : ℕ → ℕ → Wave Ω) {l : Filter ℕ} [l.NeBot]
    (P : Pt → Pt → ℝ) (s c : ℝ) (hs : 0<s) (hc : 1 ≤ s*c^2)
    (hP : ∀ p q, p.1+p.2=q.1+q.2 → p.1+p.2≤32 →
      Tendsto (fun k ↦ raw (S k) (a k) p q) l (𝓝 (P p q)))
    (h2 : ∀ i≤32, Tendsto (fun k ↦ (S k).inner (a k i) (a k i)) l (𝓝 (c*(ci i:ℝ))))
    (hbound : ∀ p q, p.1+p.2=q.1+q.2 → p.1+p.2≤32 → |s*P p q|≤(entryBound:ℝ))
    (hSq : ∀ n≤32, Tendsto (fun k ↦ s*(S k).inner (weighted (products (a k)) (wTerms n))
      (weighted (products (a k)) (wTerms n))) l (𝓝 (squareN:ℝ)))
    (htr : s*tr P ≤ ((squareN*32*32^32:Int):ℝ)) : False := by
  let K (p q : Pt) := limUnder l (fun k ↦ raw (S k) (a k) p q)
  have hp {p q : Pt} (h : p.1+p.2=q.1+q.2) (hd : p.1+p.2≤32) : K p q=P p q :=
    (hP p q h hd).limUnder_eq
  have hlim {p q : Pt} (h : p.1+p.2=q.1+q.2) (hd : p.1+p.2≤32) :
      Tendsto (fun k ↦ raw (S k) (a k) p q) l (𝓝 (K p q)) := hp h hd ▸ hP p q h hd
  apply noKernel
  refine ⟨fun p q ↦ s*K p q,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p q
    simp only [K,raw_sort]
  · intro p q
    simp only [K,raw_sym _ _ q p]
  · intro p q h hd
    simpa only [hp h hd] using hbound p q h hd
  · intro n hn v
    rw [quad_scale]
    apply mul_nonneg hs.le
    apply ge_of_tendsto (quad_limit (l:=l) (K:=fun k ↦ raw (S k) (a k)) _ ?_)
    · exact .of_forall fun k ↦ (S k).eval_gram (products (a k)) _ ▸ (S k).energy _
    · intro p hp' q hq'
      have h₁ := (pTerms_spec (List.of_mem_zip hp').1).1
      have h₂ := (pTerms_spec (List.of_mem_zip hq').1).1
      exact hlim (h₁.trans h₂.symm) (h₁.trans_le hn)
  · intro g hg v
    let ts := (hTerms g).zip v
    change _ ≤ quad ts (fun p q ↦ s*crossed K p q)
    rw [quad_scale]
    have crosslim : Tendsto (fun k ↦ quad ts (crossed (raw (S k) (a k)))) l (𝓝 (quad ts (crossed K))) := by
      apply quad_limit
      intro p hp' q hq'
      obtain ⟨h₁,h₂⟩ := hTerms_spec hg (List.of_mem_zip hp').1
      obtain ⟨h₃,h₄⟩ := hTerms_spec hg (List.of_mem_zip hq').1
      apply hlim <;> dsimp <;> omega
    have hEval k : (S k).inner (weighted (mixed (a k)) ts) (weighted (mixed (a k)) ts) =
        quad ts (crossed (raw (S k) (a k))) := by rw [(S k).eval_gram]; simp only [mix_raw]
    by_cases hz : g=0
    · rw [if_pos hz]
      have meanlim : Tendsto (fun k ↦ (S k).inner (weighted (mixed (a k)) ts) 1) l
          (𝓝 (c*(cmix ts:ℝ))) := by
        simp only [State.eval_weighted,cmix,Int.cast_list_sum,← List.map_map]
        rw [mul_list_sum]
        simp only [List.map_map]
        apply list_limit
        rintro ⟨p,x⟩ hx
        obtain ⟨hp',hd⟩ := hTerms_spec hg (List.of_mem_zip hx).1
        have he : p=(p.1,p.1) := by exact Prod.ext (by rfl) (by dsimp; omega)
        have hm (k : ℕ) : (S k).inner (mixed (a k) p) 1=(S k).inner (a k p.1) (a k p.1) := by
          unfold State.inner
          conv_lhs => rw [he,mixed_diagonal]
        simp only [hm,Function.comp_apply,Int.cast_mul]
        convert (h2 p.1 (by omega)).const_mul (x:ℝ) using 2 <;> ring
      have hh := le_of_tendsto_of_tendsto' (meanlim.pow 2) crosslim (fun k ↦ (hEval k) ▸ (S k).sub_variance _)
      change (cmix ts : ℝ)^2 ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hh hs.le,
        mul_le_mul_of_nonneg_right hc (sq_nonneg (cmix ts:ℝ))]
    · rw [if_neg hz]
      simp only [Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact mul_nonneg hs.le (ge_of_tendsto crosslim (.of_forall fun k ↦ (hEval k) ▸ (S k).energy _))
  · intro k hk
    rw [quad_scale]
    apply tendsto_nhds_unique _ (hSq k hk)
    simp only [State.eval_gram]
    apply Tendsto.const_mul
    apply quad_limit
    intro p hp' q hq'
    obtain ⟨p₀,h₀,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨q₀,h₁,rfl⟩ := List.mem_map.mp hq'
    have he := (pTerms_spec h₀).1
    have he' := (pTerms_spec h₁).1
    exact hlim (he.trans he'.symm) (he.trans_le hk)
  · rw [scaleTrace]
    suffices tr K = tr P by simpa only [this] using htr
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp'
    simp [hp (p:=p) (q:=p) rfl ((pTerms_spec hp').1.trans_le (by have:=List.mem_range.mp hk; omega))]

end ETJets
