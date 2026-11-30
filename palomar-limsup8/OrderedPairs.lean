module

public import FiniteLaw
public import Hardy

@[expose] public section
open Finset
noncomputable section
namespace ETJets
def both (p : Pt) : List Pt := if p.1=p.2 then [p] else [p,p.swap]
def ordered (k : Nat) := (List.range (k+1)).map fun i ↦ (i,k-i)
def grid := (List.range 33).flatMap fun i ↦ (List.range 33).map fun j ↦ (i,j)
def triangle := (List.range 33).flatMap ordered

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem enum_pairs : ∀ k : Fin 33, ((pTerms k).flatMap both).Perm (ordered k) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem enum_triangle : triangle.Perm (grid.filter fun p ↦ decide (p.1+p.2≤32)) := by decide +kernel

lemma list_range_sum {G : Type*} [AddCommMonoid G] (N : ℕ) (f : ℕ → G) :
    ((List.range N).map f).sum=∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

lemma order_mass {G : Type*} [AddCommGroup G] [Module ℝ G] (F : Pt → G) (h : ∀ p, F p.swap=F p)
    {k : Nat} (hk : k≤32) :
    ((pTerms k).map fun p ↦ (multiplicity p:ℝ) • F p).sum = ((ordered k).map F).sum := by
  rw [← ((enum_pairs ⟨k,by omega⟩).map F).sum_eq,List.map_flatMap,flat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases he : p.1=p.2 <;> simp [both,multiplicity,he,h,two_smul]

lemma weighted_value {Ω : Type*} [TopologicalSpace Ω] (a : ℕ → Wave Ω) (k : ℕ) (hk : k≤32) (y : Ω) :
    weighted (products a) (wTerms k) y = ETHardy.convolution (fun i ↦ a i y) (fun i ↦ a i y) k := by
  let F (p : Pt) := a p.1 y*a p.2 y
  have h (ls : List (Pt×Int)) : weighted (products a) ls y =
      (ls.map fun (p,x) ↦ (x:ℝ) • F p).sum := by
    induction ls with
    | nil => simp [weighted]
    | cons q ls ih =>
      obtain ⟨p,x⟩ := q
      change ((x:ℝ) • products a p+weighted (products a) ls) y = (x:ℝ) • F p + _
      simp [ih,products,F,List.sum_eq_foldr]
  rw [h,wTerms,List.map_map]
  change ((pTerms k).map fun p ↦ (multiplicity p:ℝ) • F p).sum = _
  rw [order_mass F (fun p ↦ mul_comm ..) hk,ordered,List.map_map,list_range_sum]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk F k).symm

def rho : ℝ := 31/32
lemma rho_pos : 0<rho := by norm_num [rho]
lemma rho_le : rho≤1 := by norm_num [rho]

lemma trace_weight {k : ℕ} (hk : k≤32) :
    (31:ℝ)^k*32^(32-k)=32^32*rho^k := by
  rw [rho,div_pow,mul_div_assoc',eq_div_iff (by positivity)]
  have h : (32:ℝ)^(32-k)*32^k=32^32 := by rw [← pow_add,Nat.sub_add_cancel hk]
  linear_combination 31^k*h

lemma sum_filter_le {α : Type*} (ls : List α) (f : α → ℝ) (g : α → Bool) (hf : ∀ x, 0≤f x) :
    ((ls.filter g).map f).sum ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih => cases h : g a <;> simp [h] <;> linarith [hf a]

lemma triangular_le (u : ℕ → ℝ) (hu : ∀ i, 0≤u i) :
    ((List.range 33).map fun k ↦ ((pTerms k).map fun p ↦ (multiplicity p:ℝ)*(u p.1*u p.2)).sum).sum
      ≤ (∑ i ∈ range 33, u i)^2 := by
  let F (p : Pt) := u p.1*u p.2
  have h : ((List.range 33).map fun k ↦ ((pTerms k).map fun p ↦ (multiplicity p:ℝ)*(u p.1*u p.2)).sum).sum =
      (triangle.map F).sum := by
    rw [triangle,List.map_flatMap,flat_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    exact order_mass F (fun p ↦ mul_comm ..) (by have := List.mem_range.mp hk; omega)
  rw [h,(enum_triangle.map F).sum_eq]
  apply (sum_filter_le grid F _ (fun p ↦ mul_nonneg (hu _) (hu _))).trans
  rw [grid,List.map_flatMap,flat_sum,list_range_sum,sq,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  simp [F,List.map_map,list_range_sum,mul_sum,Function.comp_def]

end ETJets
