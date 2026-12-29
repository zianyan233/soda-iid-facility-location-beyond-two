import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Atlas
variable {n : ℕ}
abbrev Leaf (n : ℕ) := Fin n × Fin n
abbrev Stream (n : ℕ) := Fin n → Leaf n
inductive Site (n : ℕ)
| point (x : Leaf n)
| hub (g : Fin n)
| book (S : Finset (Leaf n)) (small : S.card ≤ n)
deriving DecidableEq
open Site

def d : Site n → Site n → ℕ
| point x, point y => if x = y then 0 else if x.1 = y.1 then 2 else 4
| point x, hub g | hub g, point x => if x.1 = g then 1 else 4
| point x, book S _ | book S _, point x => if x ∈ S then 2 else 4
| hub g, hub h => if g = h then 0 else 4
| book S _, book T _ => if S = T then 0 else 4
| hub _, book _ _ | book _ _, hub _ => 3

theorem metric (a b c : Site n) :
    (d a b = 0 ↔ a = b) ∧ d a b = d b a ∧ d a c ≤ d a b + d b c := by
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> cases b <;> simp [d] <;> split_ifs <;> simp_all
  · cases a <;> cases b <;> simp [d, eq_comm]
  · cases a <;> cases b <;> cases c <;> simp only [d] <;>
      split_ifs <;> first | omega | (subst_vars; simp_all)

def save (a : Site n) (x : Leaf n) := 4 - d a (point x)
def cap : Site n → ℕ
| point _ => 4
| hub _ => 3
| book _ _ => 2

lemma single (a : Site n) (x : Leaf n) : save a x ≤ cap a := by
  cases a <;> simp only [save, d, cap] <;> split_ifs <;> omega

lemma groupSum (g : Fin n) (c : ℕ) :
    (∑ x : Leaf n, if x.1 = g then c else 0) = n * c := by
  rw [Fintype.sum_prod_type]
  rw [sum_comm]; simp

theorem budget (hn : 0 < n) (a : Site n) :
    n*n * cap a + (n-1) * (∑ x : Leaf n, save a x) ≤ n*n*6 := by
  have h : n-1+1 = n := by omega
  cases a with
  | point y =>
    have e : (∑ x : Leaf n, save (point y) x) = n*2 + 2 := by
      rw [← groupSum y.1 2]
      have eq (x : Leaf n) : save (point y) x =
          (if x.1 = y.1 then 2 else 0) + (if x = y then 2 else 0) := by
        simp only [save,d]
        split_ifs <;> first | omega | (subst_vars; simp_all)
      simp_rw [eq, sum_add_distrib]
      simp
    rw [e,cap]
    nlinarith [congrArg (fun u => u * (n*2+2)) h]
  | hub g =>
    have e : (∑ x : Leaf n, save (hub g) x) = n*3 := by
      rw [← groupSum g 3]
      apply sum_congr rfl
      intro x _
      simp only [save,d]
      split <;> rfl
    rw [e,cap]
    nlinarith [Nat.mul_le_mul_right (n*3) (Nat.sub_le n 1)]
  | book S hs =>
    have e : (∑ x : Leaf n, save (book S hs) x) = S.card*2 := by
      have eq (x : Leaf n) : save (book S hs) x = if x ∈ S then 2 else 0 := by
        simp only [save,d]
        split <;> rfl
      simp_rw [eq]
      rw [← sum_filter]
      simp
    rw [e,cap]
    nlinarith [Nat.mul_le_mul (Nat.sub_le n 1) hs]

def swapAt (j : Fin n) (w : Stream n × Leaf n) : Stream n × Leaf n :=
  (Function.update w.1 j w.2, w.1 j)

def swapEquiv (j : Fin n) : Stream n × Leaf n ≃ Stream n × Leaf n :=
  Function.Involutive.toPerm (swapAt j) (by
    intro w
    simp [swapAt])

def Before {α : Type} (f : Stream n → α) (j : Fin n) :=
  ∀ u v, (∀ i : Fin n, i < j → u i = v i) → f u = f v

theorem fresh (j : Fin n) (f : Stream n → Leaf n → ℕ) (h : Before f j) :
    n*n * (∑ u : Stream n, f u (u j)) = ∑ u : Stream n, ∑ x : Leaf n, f u x := by
  have e := Fintype.sum_equiv (swapEquiv j)
    (fun w : Stream n × Leaf n => f w.1 (w.1 j)) (fun w => f w.1 w.2) (by
      intro w
      change f w.1 (w.1 j) = f (Function.update w.1 j w.2) (w.1 j)
      rw [h w.1 (Function.update w.1 j w.2) (by
        intro i hi
        rw [Function.update_of_ne (ne_of_lt hi)])])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simpa [Leaf, mul_sum, Fintype.card_prod] using e

-- Each purchase may depend on the current leaf but not the future.
abbrev Purchases (n : ℕ) := Stream n → Fin n → Finset (Site n)
def Adapted (A : Purchases n) :=
  ∀ u v i, (∀ t, t ≤ i → u t = v t) → A u i = A v i

def credit (P : Finset (Site n)) (x : Leaf n) := ∑ a ∈ P, save a x
def gain (A : Purchases n) (u : Stream n) (i j : Fin n) :=
  if i ≤ j then credit (A u i) (u j) else 0

lemma purchase (hn : 0 < n) {A : Purchases n} (ha : Adapted A) (i : Fin n) :
    (∑ u, ∑ j, gain A u i j) ≤ ∑ u, 6 * (A u i).card := by
  let E := univ.erase i
  let B := ∑ u : Stream n, ∑ x : Leaf n, credit (A u i) x
  have later (j : Fin n) (hj : j ∈ E) : n*n * (∑ u, gain A u i j) ≤ B := by
    by_cases h : i ≤ j
    · have hj' := lt_of_le_of_ne h (Ne.symm (mem_erase.mp hj).1)
      simp only [gain, h, ite_true]
      exact le_of_eq (fresh j (fun u => credit (A u i)) (by
        intro u v huv
        dsimp only
        rw [ha u v i (fun t ht => huv t (lt_of_le_of_lt ht hj'))]))
    · simp [gain,h]
  have count : E.card = n-1 := by simp [E]
  have allLater : n*n * (∑ j ∈ E, ∑ u, gain A u i j) ≤ (n-1)*B := by
    rw [mul_sum]
    simpa only [sum_const, nsmul_eq_mul,Nat.cast_id, count] using sum_le_sum later
  have now : n*n * (∑ u, gain A u i i) + (n-1)*B ≤ n*n * (∑ u, 6*(A u i).card) := by
    unfold B
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro u _
    simp only [gain, le_refl, ite_true, credit]
    rw [sum_comm (s := univ) (t := A u i), mul_sum, mul_sum, ← sum_add_distrib]
    have hh (a : Site n) (_ : a ∈ A u i) :
        n*n * save a (u i) + (n-1) * (∑ x : Leaf n, save a x) ≤ n*n*6 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (single _ _)) _).trans (budget hn a)
    exact (sum_le_sum hh).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id];ring)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hn)
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ i), mul_add]
  exact (Nat.add_le_add_left allLater _).trans now

def paid (A : Purchases n) (bill : Stream n → Fin n → ℕ) (u : Stream n) :=
  ∑ i, (6 * (A u i).card + bill u i)

def Covered (A : Purchases n) (bill : Stream n → Fin n → ℕ) :=
  ∀ u j, ∃ i, i ≤ j ∧ ∃ a ∈ A u i, d a (point (u j)) ≤ bill u j

theorem online (hn : 0 < n) {A : Purchases n} (ha : Adapted A)
    {bill : Stream n → Fin n → ℕ} (hc : Covered A bill) :
    Fintype.card (Stream n) * (4*n) ≤ ∑ u, paid A bill u := by
  have one (u : Stream n) (j : Fin n) : 4 ≤ bill u j + ∑ i, gain A u i j := by
    obtain ⟨i, hi, a, h, hbill⟩ := hc u j
    have e : save a (u j) ≤ gain A u i j := by
      simp only [gain,hi,ite_true]
      exact single_le_sum (f := fun z => save z (u j)) (fun _ _ => Nat.zero_le _) h
    have r := e.trans (single_le_sum (f := fun t => gain A u t j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    unfold save at r
    omega
  have h := sum_le_sum (s := univ) (fun u _ => sum_le_sum (s := univ) (fun j _ => one u j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at h
  rw [Nat.mul_comm n 4] at h
  simp only [paid,sum_add_distrib]
  rw [add_comm]
  refine h.trans (Nat.add_le_add_left ?_ _)
  simp_rw [show ∀ u, (∑ j, ∑ i, gain A u i j) = ∑ i, ∑ j, gain A u i j from
    fun u => sum_comm]
  rw [sum_comm, sum_comm (f := fun u i => 6 * (A u i).card)]
  exact sum_le_sum fun i _ => purchase hn ha i

def hits (u : Stream n) (g : Fin n) (t : ℕ) :=
  ∑ i : Fin n, if i.val < t ∧ (u i).1 = g then 1 else 0
def reached (u : Stream n) (g : Fin n) (t r : ℕ) :=
  if r ≤ hits u g t then 1 else 0
def count (g : Fin n) (t r : ℕ) := ∑ u : Stream n, reached u g t r

lemma hitStep (u : Stream n) (g : Fin n) {t : ℕ} (ht : t < n) :
    hits u g (t+1) = hits u g t + if (u ⟨t,ht⟩).1 = g then 1 else 0 := by
  have e (i : Fin n) : (if i.val < t + 1 ∧ (u i).1 = g then 1 else 0 : ℕ) =
      (if i.val < t ∧ (u i).1 = g then 1 else 0) +
      (if i = ⟨t,ht⟩ then (if (u i).1 = g then 1 else 0) else 0) := by
    have htval : (⟨t,ht⟩ : Fin n).val = t := rfl
    split_ifs <;> omega
  unfold hits
  simp_rw [e, sum_add_distrib]
  simp

lemma recurrence (g : Fin n) (t r : ℕ) (ht : t < n) :
    n * count g (t+1) (r+1) + count g t (r+1) =
    n * count g t (r+1) + count g t r := by
  let f := fun (u : Stream n) (x : Leaf n) =>
    if x.1 = g then (if hits u g t = r then 1 else 0 : ℕ) else 0
  let j : Fin n := ⟨t,ht⟩
  have h : Before f j := by
    intro u v huv
    have e : hits u g t = hits v g t := by
      apply sum_congr rfl
      intro i _
      by_cases h : i.val < t
      · rw [huv i h]
      · simp [h]
    simp only [f,e]
  have eq := fresh j f h
  have aux (u : Stream n) : (∑ x, f u x) = n*(if hits u g t = r then 1 else 0) :=
    groupSum g _
  simp_rw [aux] at eq
  rw [← mul_sum, mul_assoc] at eq
  have q := Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) eq
  have e1 (u : Stream n) : reached u g (t+1) (r+1) = reached u g t (r+1) + f u (u j) := by
    simp only [reached,hitStep u g ht,f,j]
    split_ifs <;> omega
  have e2 (u : Stream n) : reached u g t r =
      (if hits u g t = r then 1 else 0) + reached u g t (r+1) := by
    unfold reached
    split_ifs <;> omega
  unfold count
  simp_rw [e1,e2,sum_add_distrib,mul_add,q]
  omega

lemma countMono (g : Fin n) (r t : ℕ) (ht : t < n) :
    count g t r ≤ count g (t+1) r := by
  apply sum_le_sum
  intro u _
  simp only [reached,hitStep u g ht]
  split_ifs <;> omega

theorem block (g : Fin n) (t r k : ℕ) (ht : t+k ≤ n) :
    k * count g t r + n * count g t (r+1) ≤ (n+k) * count g (t+k) (r+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : t+k < n := by omega
    have mono : count g t r ≤ count g (t+k) r := by
      clear ih ht
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (countMono g r (t+k) (by omega))
    rw [← Nat.add_assoc t k 1]
    nlinarith only [ih (by omega), recurrence g (t+k) r h, mono,
      Nat.mul_le_mul_left (k+1) (countMono g (r+1) (t+k) h)]

theorem frequent (g : Fin n) {k : ℕ} (hk : 0 < k) (hn : n = 7*k) :
    Fintype.card (Stream n) ≤ 8^7 * count g n 7 := by
  have aux (r : ℕ) (hr : r ≤ 7) :
      Fintype.card (Stream n) ≤ 8^r * count g (r*k) r := by
    induction r with
    | zero => simp [count,reached]
    | succ r ih =>
      have hh := block g (r*k) r k (by nlinarith)
      have hl : count g (r*k) r ≤ 8 * count g ((r+1)*k) (r+1) := by
        apply Nat.le_of_mul_le_mul_left _ hk
        rw [Nat.succ_mul r k, ← mul_assoc, show k * 8 = n+k by omega]
        exact (Nat.le_add_right _ _).trans hh
      rw [pow_succ,mul_assoc]
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ hl)
  have e := aux 7 le_rfl
  rwa [← hn] at e

def heavy (u : Stream n) := univ.filter (fun g => 7 ≤ hits u g n)
def globalSite (u : Stream n) : Site n :=
  book (univ.image u) (card_image_le.trans (by simp))
def shops (u : Stream n) := insert (globalSite u) ((heavy u).image hub)
def route (u : Stream n) (i : Fin n) :=
  if (u i).1 ∈ heavy u then hub (u i).1 else globalSite u

theorem feasible (u : Stream n) (i : Fin n) : route u i ∈ shops u := by
  unfold route shops
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ ‹_›)
  · exact mem_insert_self ..

def price (u : Stream n) (S : Finset (Site n)) (r : Fin n → Site n) :=
  6 * S.card + ∑ i, d (r i) (point (u i))
def bench (u : Stream n) := price u (shops u) (route u)

theorem offline (u : Stream n) : bench u + (heavy u).card ≤ 6 + 2*n := by
  have h₁ : (shops u).card ≤ (heavy u).card + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
  have h₂ : (heavy u).card * 7 ≤ ∑ g ∈ heavy u, hits u g n := by
    have a := sum_le_sum (s := heavy u) (f := fun _ => 7)
      (g := fun g => hits u g n) (fun g hg => (mem_filter.mp hg).2)
    simpa using a
  have h₃ : (∑ i, d (route u i) (point (u i))) + (∑ g ∈ heavy u, hits u g n) = n*2 := by
    unfold hits
    rw [sum_comm (s := heavy u), ← sum_add_distrib]
    have unit (i : Fin n) : d (route u i) (point (u i)) +
        (∑ g ∈ heavy u, if i.val < n ∧ (u i).1 = g then 1 else 0) = 2 := by
      have e : u i ∈ univ.image u := mem_image_of_mem _ (mem_univ i)
      by_cases hh : (u i).1 ∈ heavy u
      · simp [route,hh,d,i.isLt]
      · simp [route,hh,d,i.isLt,globalSite,e]
    simp_rw [unit]
    simp
  unfold bench price
  omega

abbrev scale : ℕ := 8^7

theorem offlineTotal {k : ℕ} (hk : 0 < k) (hn : n = 7*k) :
    scale * (∑ u : Stream n, bench u) + n * Fintype.card (Stream n) ≤
      scale * (Fintype.card (Stream n) * (6 + 2*n)) := by
  have a := sum_le_sum (s := univ) (fun g _ => frequent g hk hn)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id, ← mul_sum] at a
  have b : (∑ g : Fin n, count g n 7) = ∑ u : Stream n, (heavy u).card := by
    unfold count reached heavy
    rw [sum_comm]
    simp
  rw [b] at a
  have e := sum_le_sum (s := univ) (fun u : Stream n => fun _ => offline u)
  simp only [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at e
  refine (Nat.add_le_add_left a _).trans ?_
  rw [← mul_add]
  rw [← mul_add] at e
  exact Nat.mul_le_mul_left _ e

-- Separation against the cost of a particular feasible offline solution.
theorem separation {k : ℕ} (hk : 0 < k) (hn : n = 7*k) (big : 12*scale ≤ n)
    {A : Purchases n} (ha : Adapted A) {bill : Stream n → Fin n → ℕ} (hc : Covered A bill) :
    (8*scale+1) * (∑ u : Stream n, bench u) < 4*scale * (∑ u, paid A bill u) := by
  have hp : 0 < n := by omega
  let _ : NeZero n := ⟨hp.ne'⟩
  let N := Fintype.card (Stream n)
  have hN : 0 < N := Fintype.card_pos
  have l := online hp ha hc
  have b := offlineTotal hk hn
  have z := Nat.mul_le_mul_right N big
  have m := Nat.mul_pos hp hN
  unfold scale at *
  dsimp [N] at *
  nlinarith only [l,b,z,m]

def Possible (u : Stream n) (b : ℕ) :=
  ∃ S : Finset (Site n), ∃ r : Fin n → Site n, (∀ i, r i ∈ S) ∧ price u S r = b
lemma possibleBench (u : Stream n) : Possible u (bench u) :=
  ⟨shops u, route u, feasible u, rfl⟩
lemma hasPlan (u : Stream n) : ∃ b, Possible u b := ⟨_, possibleBench u⟩

open scoped Classical in
noncomputable def optimum (u : Stream n) := Nat.find (hasPlan u)

theorem optimal (u : Stream n) :
    Possible u (optimum u) ∧ ∀ b, Possible u b → optimum u ≤ b := by
  classical
  exact ⟨Nat.find_spec (hasPlan u), fun _ h => Nat.find_min' (hasPlan u) h⟩

-- Finite mixtures of arbitrary causal opening maps with feasible service.
theorem randomized {k : ℕ} (hk : 0 < k) (hn : n = 7*k) (big : 12*scale ≤ n)
    {R : Type} [Fintype R] (p : R → ℝ) (nn : ∀ r, 0 ≤ p r) (mass : ∑ r, p r = 1)
    (A : R → Purchases n) (bill : R → Stream n → Fin n → ℕ)
    (ha : ∀ r, Adapted (A r)) (hc : ∀ r, Covered (A r) (bill r)) :
    ((8*scale+1 : ℕ) : ℝ) * (∑ u : Stream n, (optimum u : ℝ)) <
      ((4*scale : ℕ) : ℝ) * ∑ r, p r * ∑ u, (paid (A r) (bill r) u : ℝ) := by
  have os : (∑ u : Stream n, optimum u) ≤ ∑ u : Stream n, bench u :=
    sum_le_sum fun u _ => (optimal u).2 _ (possibleBench u)
  have e (r : R) : (8*scale+1) * (∑ u : Stream n, optimum u) + 1 ≤
      4*scale * (∑ u, paid (A r) (bill r) u) :=
    Nat.succ_le_of_lt ((Nat.mul_le_mul_left _ os).trans_lt
      (separation hk hn big (ha r) (hc r)))
  let X := ((8*scale+1 : ℕ) : ℝ) * (∑ u : Stream n, (optimum u : ℝ))
  have pt (r : R) : p r * (X+1) ≤ ((4*scale : ℕ) : ℝ) *
        (p r * ∑ u, (paid (A r) (bill r) u : ℝ)) := by
    rw [mul_left_comm _ (p r)]
    apply mul_le_mul_of_nonneg_left _ (nn r)
    unfold X
    exact_mod_cast e r
  have h := sum_le_sum (s := univ) (fun r _ => pt r)
  rw [← sum_mul, mass,one_mul,← mul_sum] at h
  exact lt_of_lt_of_le (lt_add_one X) h

#print axioms metric
#print axioms budget
#print axioms fresh
#print axioms purchase
#print axioms online
#print axioms recurrence
#print axioms block
#print axioms frequent
#print axioms feasible
#print axioms offline
#print axioms offlineTotal
#print axioms separation
#print axioms optimal
#print axioms randomized
end Atlas
