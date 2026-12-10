import Mathlib

open Finset

/-- A square set-entry partition matrix. The index `t : Fin n` represents label `t.val + 1`. -/
structure ChernFuFixedImage.NativePM (n k : ℕ) where
  cell : Fin k → Fin k → Finset (Fin n)
  upper : ∀ r c, c < r → cell r c = ∅
  partition : ∀ t, ∃! p : Fin k × Fin k, t ∈ cell p.1 p.2
  row_nonempty : ∀ r, ∃ c t, t ∈ cell r c
  column_nonempty : ∀ c, ∃ r t, t ∈ cell r c
  label_order : ∀ a b r c s d, a < b → a ∈ cell r c → b ∈ cell s d → c ≤ d

noncomputable def ChernFuFixedImage.location {n k : ℕ} (P : ChernFuFixedImage.NativePM n k)
    (t : Fin n) : Fin k × Fin k :=
  (P.partition t).exists.choose

def ChernFuFixedImage.column {n k : ℕ} (P : ChernFuFixedImage.NativePM n k)
    (c : Fin k) : Finset (Fin n) :=
  univ.filter (fun t => ∃ r, t ∈ P.cell r c)

/-- The fixed CDK map sums the sizes of the columns strictly before the label's row. -/
noncomputable def ChernFuFixedImage.fixedPi {n k : ℕ} (P : ChernFuFixedImage.NativePM n k)
    (t : Fin n) : ℕ :=
  ∑ c ∈ univ.filter (fun c => c < (ChernFuFixedImage.location P t).1),
    (ChernFuFixedImage.column P c).card

noncomputable def ChernFuFixedImage.columnLeast {n k : ℕ}
    (P : ChernFuFixedImage.NativePM n k) (c : Fin k) : ℕ :=
  ((ChernFuFixedImage.column P c).min' (by
    obtain ⟨r, t, ht⟩ := P.column_nonempty c
    exact ⟨t, by
      simp only [ChernFuFixedImage.column, mem_filter, mem_univ, true_and]
      exact ⟨r, ht⟩⟩)).val + 1

/-- An improper matrix has neither a proper ascent nor a proper descent. -/
noncomputable def ChernFuFixedImage.Improper {n k : ℕ} (P : ChernFuFixedImage.NativePM n k) : Prop :=
  ∀ (j : Fin n) (h : j.val + 1 < n),
    let here := ChernFuFixedImage.location P j
    let next := ChernFuFixedImage.location P ⟨j.val + 1, h⟩
    let least := ChernFuFixedImage.columnLeast P here.2
    ¬ (here.2 = next.2 ∧ here.1 < next.1 ∧ (j.val + 1) % 2 = least % 2) ∧
    ¬ (here.2 = next.2 ∧ next.1 < here.1 ∧ (j.val + 1) % 2 = least % 2)

def ChernFuFixedImage.alphabet {n : ℕ} (e : Fin n → ℕ) : Finset ℕ :=
  univ.image e

/-- The largest occurring value below `i`, with default zero. -/
def ChernFuFixedImage.previous {n : ℕ} (e : Fin n → ℕ) (i : ℕ) : ℕ :=
  ((ChernFuFixedImage.alphabet e).filter (fun a => a < i)).sup id

def ChernFuFixedImage.Phi {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ∀ (j : Fin n) (h : j.val + 1 < n),
    j.val + 1 ∉ ChernFuFixedImage.alphabet e →
    (j.val + 1 - ChernFuFixedImage.previous e (j.val + 1)) % 2 = 1 →
    e j = e ⟨j.val + 1, h⟩

/-- Chern and Fu, arXiv:2508.21318v2, Question 5.5. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (e : List ℕ), e.length = n →
    (∀ i : ℕ, i < e.length → e.getD i 0 ≤ i) →
    let entries := fun t : Fin n => e.getD t.val 0
    (∃ (k : ℕ) (P : ChernFuFixedImage.NativePM n k),
      ChernFuFixedImage.Improper P ∧ ChernFuFixedImage.fixedPi P = entries) ↔
    ChernFuFixedImage.Phi entries
