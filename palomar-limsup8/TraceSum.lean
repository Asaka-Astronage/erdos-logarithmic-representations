module

public import TraceEnergy

@[expose] public section
open ETJets ETDisc ETEnergy ETTrace Filter Finset
open scoped Topology
noncomputable section
namespace ETTrace
variable {Ω : Type*} [TopologicalSpace Ω]

def diagTest (a : ℕ → Wave Ω) (p : Pt) := pairing (products a p) (products a p)
def traceTest (a : ℕ → Wave Ω) : Test Ω :=
  ((List.range 33).map fun k ↦ ((pTerms k).map fun p ↦
    ((ETJets.multiplicity p * 31^k * 32^(32-k):Int):ℝ) • diagTest a p).sum).sum

lemma evalTrace (S : State Ω) (a : ℕ → Wave Ω) : S.E (traceTest a) = tr (raw S a) := by
  simp only [traceTest,map_list_sum,List.map_map,Function.comp_def,map_smul,smul_eq_mul]
  rfl

lemma pointTrace (a : ℕ → Wave Ω) (y : Ω) : traceTest a y ≤ 32^32*U a y^2 := by
  let u (i : ℕ) := ‖a i y‖^2*rho^i
  have hu i : 0≤u i := mul_nonneg (sq_nonneg _) (pow_pos rho_pos _).le
  let ev := ContinuousMap.evalCLM (R:=ℝ) (M:=ℝ) y
  change ev (traceTest a) ≤ _
  rw [show ev (traceTest a) = 32^32*((List.range 33).map fun k ↦
      ((pTerms k).map fun p ↦ (ETJets.multiplicity p:ℝ)*(u p.1*u p.2)).sum).sum by
    simp only [traceTest,map_list_sum,List.map_map,Function.comp_def,map_smul,smul_eq_mul,
      mul_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    try simp only [Function.comp_apply,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have h := (pTerms_spec hp).1
    have H := trace_weight (k:=k) (by have:=List.mem_range.mp hk; omega)
    change ((ETJets.multiplicity p*31^k*32^(32-k):Int):ℝ)*pairing (products a p) (products a p) y =
      32^32*((ETJets.multiplicity p:ℝ)*(u p.1*u p.2))
    rw [diag_norm]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,products,ContinuousMap.mul_apply,norm_mul,mul_pow,u]
    rw [mul_assoc (ETJets.multiplicity p:ℝ),H,← h,pow_add]
    ring]
  exact mul_le_mul_of_nonneg_left (triangular_le u hu) (by positivity)

theorem state_trace (S : State Ω) (G : Family Ω) :
    tr (raw S G.coef) ≤ 32^32*S.E (G.meanPower radius radius_pos.le radius_lt 2) := by
  rw [← evalTrace]
  have hh := state_mono S (f:=traceTest G.coef) (g:=(32^32:ℝ) • G.meanPower radius radius_pos.le radius_lt 2)
    (fun y ↦ (pointTrace G.coef y).trans (mul_le_mul_of_nonneg_left (U_bound G y) (by positivity)))
  simpa only [map_smul,smul_eq_mul] using hh

lemma trace_limit {l : Filter ℕ} (K : ℕ → Pt → Pt → ℝ) (P : Pt → Pt → ℝ)
    (h : ∀ p q, p.1+p.2=q.1+q.2 → p.1+p.2≤32 → Tendsto (fun k ↦ K k p q) l (𝓝 (P p q))) :
    Tendsto (fun k ↦ tr (K k)) l (𝓝 (tr P)) := by
  apply list_limit
  intro k hk
  apply list_limit
  intro p hp
  have hd := (pTerms_spec hp).1
  exact (h p p rfl (hd.trans_le (by have:=List.mem_range.mp hk; omega))).const_mul _

end ETTrace
