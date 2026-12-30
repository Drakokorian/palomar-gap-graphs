module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Reconstructing numerical semigroups from unoriented gap graphs
Daniel Cahill · companion to aiXiv:2612.11771v1
AI-assisted proof development, with details in the accompanying manuscript.

The main theorems are Gap.original and Gap.no_counterexample. This module stops at uniqueness. The algorithmic extensions are outside the comparison.
-/

/-! ## Base -/

/-! Common definitions. A vertex name is just a handle for looking up adjacency.
All graph predicates and counts are restricted to the displayed finite domain. -/
namespace Gap
open Finset
abbrev Vert := Finset ℕ
abbrev Adj := ℕ → ℕ → Bool
def Simple (V : Vert) (G : Adj) : Prop :=
  (∀ a ∈ V, G a a = false) ∧ (∀ a ∈ V, ∀ b ∈ V, G a b = G b a)
def Orient (V : Vert) (G O : Adj) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, (O a b || O b a) = G a b ∧ (O a b && O b a) = false
def Trans (V : Vert) (O : Adj) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, O a b = true → O b c = true → O a c = true
def nbr (V : Vert) (G : Adj) (a : ℕ) : Vert := V.filter (fun b => G a b)
def degree (V : Vert) (G : Adj) (a : ℕ) : ℕ := (nbr V G a).card
def indeg (V : Vert) (O : Adj) (a : ℕ) : ℕ := (V.filter (fun b => O b a)).card
def sq (V : Vert) (x : ℕ → ℕ) : ℕ := ∑ a ∈ V, x a ^ 2
def linear (V : Vert) (G O : Adj) : ℕ := ∑ a ∈ V, indeg V O a * degree V G a
def forward (G : Adj) : Adj := fun a b => decide (a < b) && G a b
def edges (V : Vert) (G : Adj) : ℕ := ∑ a ∈ V, indeg V (forward G) a

/-- Finite complement representation, with no bound on its size. -/
structure NS where
  H : Vert
  zero : 0 ∉ H
  add : ∀ {a b : ℕ}, a ∉ H → b ∉ H → a + b ∉ H

def NS.graph (S : NS) : Adj := fun a b => decide (a ≠ b ∧ (a - b) + (b - a) ∉ S.H)

end Gap

/-! ## Graph -/

/-! Oriented counting and the induced-edge profile of a finite simple graph. -/
namespace Gap
open Finset
variable {V W U : Vert} {G J O : Adj}

theorem NS.simple (S : NS) : Simple S.H S.graph := by
  constructor
  · intro a _
    simp [NS.graph]
  · intro a _ b _
    simp only [NS.graph, ne_comm (a := b) (b := a), add_comm (b - a) (a - b)]

theorem Simple.subset (hs : Simple V G) (h : W ⊆ V) : Simple W G :=
  ⟨fun a ha => hs.1 a (h ha), fun a ha b hb => hs.2 a (h ha) b (h hb)⟩

theorem Orient.subset (ho : Orient V G O) (h : W ⊆ V) : Orient W G O :=
  fun a ha b hb => ho a (h ha) b (h hb)

theorem forward_orient (hs : Simple V G) : Orient V G (forward G) := by
  intro a ha b hb
  rcases lt_trichotomy a b with h | h | h
  · simp [forward, h, not_lt.mpr h.le]
  · subst b
    simp [forward, hs.1 a ha]
  · simp [forward, h, not_lt.mpr h.le, hs.2 b hb a ha]

theorem numerical_trans (S : NS) : Trans S.H (forward S.graph) := by
  intro a _ b _ c _ hab hbc
  simp only [forward, NS.graph, Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨by omega, by omega, ?_⟩
  have t := S.add hab.2.2 hbc.2.2
  rwa [show a - c + (c - a) = (a - b + (b - a)) + (b - c + (c - b)) by omega]

theorem edges_congr (h : ∀ a ∈ V, ∀ b ∈ V, G a b = J a b) :
    edges V G = edges V J := by
  apply sum_congr rfl
  intro a ha
  unfold indeg
  congr 1
  apply filter_congr
  intro b hb
  rw [forward, forward, h b hb a ha]

/-- Every new edge is counted by exactly one of its two possible arcs. -/
theorem sum_insert_arcs {a : ℕ} (ha : a ∉ V) (ho : Orient (insert a V) G O) :
    (∑ b ∈ insert a V, indeg (insert a V) O b) =
      (∑ b ∈ V, indeg V O b) + degree V G a := by
  have h : O a a = false := by
    simpa using (ho a (mem_insert_self _ _) a (mem_insert_self _ _)).2
  simp only [indeg, degree, nbr, card_filter, sum_insert ha, h, Bool.false_eq_true,
    ↓reduceIte, zero_add, sum_add_distrib]
  rw [← add_assoc, add_comm _ (∑ b ∈ V, ∑ c ∈ V, if O c b then 1 else 0), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro b hb
  obtain ⟨h₁,h₂⟩ := ho a (mem_insert_self _ _) b (mem_insert_of_mem hb)
  rw [← h₁]
  cases p : O a b <;> cases q : O b a <;> simp_all

theorem edges_insert {a : ℕ} (ha : a ∉ V) (hs : Simple (insert a V) G) :
    edges (insert a V) G = edges V G + degree V G a :=
  sum_insert_arcs ha (forward_orient hs)

theorem sum_indeg (hs : Simple V G) (ho : Orient V G O) :
    (∑ a ∈ V, indeg V O a) = edges V G := by
  induction V using Finset.induction_on with
  | empty => simp [edges]
  | @insert a V ha ih =>
    rw [sum_insert_arcs ha ho, edges_insert ha hs,
      ih (hs.subset (subset_insert _ _)) (ho.subset (subset_insert _ _))]

/-- The extension outside the specified interval is zero. -/
def profile (V : Vert) (G : Adj) (k : ℕ) : ℕ :=
  if h : k ≤ V.card then
    ((V.powersetCard k).image (fun U => edges U G)).min'
      ((powersetCard_nonempty.mpr h).image _)
  else 0

theorem profile_le (h : U ⊆ V) : profile V G U.card ≤ edges U G := by
  rw [profile, dif_pos (card_le_card h)]
  exact min'_le _ _ (mem_image_of_mem _ (mem_powersetCard.mpr ⟨h, rfl⟩))

theorem profile_attain (V : Vert) (G : Adj) (k : ℕ) (h : k ≤ V.card) :
    ∃ U ⊆ V, U.card = k ∧ profile V G k = edges U G := by
  rw [profile, dif_pos h]
  obtain ⟨U,hu,he⟩ := mem_image.mp (min'_mem _ ((powersetCard_nonempty.mpr h).image
    (fun U => edges U G)))
  exact ⟨U, (mem_powersetCard.mp hu).1, (mem_powersetCard.mp hu).2, he.symm⟩

end Gap

/-! ## Exchange -/

/-!
# The Frobenius exchange

Positive nongaps count the lower neighbours. The full degree bound uses a
translated copy of these nongaps. For the exchange, omitted neighbours of
the largest gap require a different injection, using a reflection.
-/
namespace Gap
open Finset

variable (S : NS) {a b F s : ℕ}

/-- The positive elements of the semigroup through the specified endpoint. -/
def positives (a : ℕ) : Vert := (Icc 1 a).filter (· ∉ S.H)

theorem mem_positives : s ∈ positives S a ↔ 1 ≤ s ∧ s ≤ a ∧ s ∉ S.H := by
  simp only [positives, mem_filter, mem_Icc, and_assoc]

/-- Count both sides of the partition to avoid any truncated subtraction. -/
theorem count_positives (a : ℕ) :
    (positives S a).card + (S.H.filter (· ≤ a)).card = a := by
  have he : S.H.filter (· ≤ a) = (Icc 1 a).filter (· ∈ S.H) := by
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hx, hxa⟩
      have : x ≠ 0 := by rintro rfl; exact S.zero hx
      exact ⟨⟨by omega, hxa⟩, hx⟩
    · exact fun ⟨⟨_, hxa⟩, hx⟩ ↦ ⟨hx, hxa⟩
  rw [Nat.add_comm, he, positives, card_filter_add_card_filter_not, Nat.card_Icc]
  omega

/-- Subtracting a nongap from a sufficiently large gap always yields a gap. -/
theorem gap_sub (ha : a ∈ S.H) (hs : s ∉ S.H) (hle : s ≤ a) : a - s ∈ S.H := by
  by_contra hn
  have := S.add hn hs
  rw [Nat.sub_add_cancel hle] at this
  exact this ha

private theorem forward_iff : forward S.graph b a = true ↔ b < a ∧ a - b ∉ S.H := by
  simp only [forward, NS.graph, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : b < a
  · simp [h, h.ne, Nat.sub_eq_zero_of_le h.le]
  · simp [h]

private theorem graph_down (h : b < a) : S.graph a b = true ↔ a - b ∉ S.H := by
  simp [NS.graph, h.ne', Nat.sub_eq_zero_of_le h.le]

private theorem graph_up (h : a < b) : S.graph a b = true ↔ b - a ∉ S.H := by
  simp [NS.graph, h.ne, Nat.sub_eq_zero_of_le h.le]

private theorem graph_distinct (h : S.graph a b = true) : a ≠ b :=
  (of_decide_eq_true h : a ≠ b ∧ (a - b) + (b - a) ∉ S.H).1

/-- The bijection and its inverse are both subtraction from the gap. -/
theorem lower_bijection (ha : a ∈ S.H) :
    Set.BijOn (fun s => a - s) (positives S a)
      (S.H.filter (fun b => forward S.graph b a) : Vert) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hp, hle, hns⟩ := (mem_positives S).mp hs
    exact mem_filter.mpr ⟨gap_sub S ha hns hle, (forward_iff S).mpr
      ⟨by dsimp; omega, by rwa [show a - (a - s) = s by omega]⟩⟩
  · intro x hx y hy he
    have := ((mem_positives S).mp hx).2.1
    have := ((mem_positives S).mp hy).2.1
    dsimp at he
    omega
  · intro b hb
    have hba := (forward_iff S).mp (mem_filter.mp hb).2
    exact ⟨a - b, (mem_positives S).mpr ⟨by omega, by omega, hba.2⟩, by dsimp; omega⟩

theorem indeg_positives (ha : a ∈ S.H) :
    indeg S.H (forward S.graph) a = (positives S a).card := by
  have h := lower_bijection S ha
  exact (card_nbij (fun s => a - s) (fun _ hs => h.1 hs) h.2.1 h.2.2).symm

/-- The index of a gap is the number of gaps up to and including it. -/
theorem lower (ha : a ∈ S.H) :
    indeg S.H (forward S.graph) a + (S.H.filter (fun b => b ≤ a)).card = a := by
  rw [indeg_positives S ha, count_positives]

/-- The upper neighbours are sent to differences at most `t`, and the lower
neighbours to the shifted differences above `t`. -/
def degreeImage (a t b : ℕ) : ℕ := if b < a then t + (a - b) else b - a

/-- Below `a` the exchange fixes a neighbour. Above `a` it reflects the
neighbour in the interval with endpoints `a` and `F`. -/
def reflectGap (F a b : ℕ) : ℕ := if b < a then b else F + a - b

theorem reflectGap_injective {c : ℕ} (hb : b < F) (hc : c < F)
    (h : reflectGap F a b = reflectGap F a c) : b = c := by
  unfold reflectGap at h
  split_ifs at h <;> omega

/-- The Frobenius vertex sees only lower neighbours. -/
theorem degree_top (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F) :
    degree S.H S.graph F = (positives S F).card := by
  rw [← indeg_positives S hF]
  unfold degree nbr indeg
  congr 1
  ext b
  simp only [mem_filter, forward_iff]
  constructor
  · rintro ⟨hb, hadj⟩
    have hlt : b < F := lt_of_le_of_ne (hm _ hb) (graph_distinct S hadj).symm
    exact ⟨hb, hlt, (graph_down S hlt).mp hadj⟩
  · rintro ⟨hb, hlt, hng⟩
    exact ⟨hb, (graph_down S hlt).mpr hng⟩

theorem degree_top_add_genus (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F) :
    degree S.H S.graph F + S.H.card = F := by
  have hc := count_positives S F
  rw [filter_true_of_mem hm] at hc
  rw [degree_top S hF hm]
  exact hc

/-- Auxiliary bound for finite enumeration. The positive nongaps reflect
into gaps strictly below the Frobenius vertex. -/
theorem frobenius_bound (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F) :
    F + 1 ≤ 2 * S.H.card := by
  have he : nbr S.H S.graph F ⊆ S.H.erase F := by
    intro b hb
    obtain ⟨hg, hed⟩ := mem_filter.mp hb
    exact mem_erase.mpr ⟨(graph_distinct S hed).symm, hg⟩
  have hd : degree S.H S.graph F ≤ (S.H.erase F).card := card_le_card he
  have := degree_top_add_genus S hF hm
  have := card_erase_add_one hF
  omega

/-- For every vertex, its degree is bounded by the degree of the Frobenius
vertex. The maximal shift includes zero even if there is no upper neighbour. -/
theorem degree_maximal (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F) (ha : a ∈ S.H) :
    degree S.H S.graph a ≤ degree S.H S.graph F := by
  let shifts := (range (F + 1)).filter (fun s => s ∉ S.H ∧ a + s ∈ S.H)
  have hn : shifts.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (by omega), S.zero, by rwa [Nat.add_zero]⟩⟩
  let t := shifts.max' hn
  have ht : t ∈ shifts := shifts.max'_mem hn
  obtain ⟨hts, hta⟩ := (mem_filter.mp ht).2
  have hbound := hm _ hta
  have hupper (b : ℕ) (hb : b ∈ nbr S.H S.graph a) : b - a ≤ t := by
    obtain ⟨hg, hadj⟩ := mem_filter.mp hb
    by_cases h : a < b
    · have hbf := hm _ hg
      exact shifts.le_max' (b - a) (mem_filter.mpr
        ⟨mem_range.mpr (by omega), (graph_up S h).mp hadj, by rwa [Nat.add_sub_of_le h.le]⟩)
    · omega
  rw [degree_top S hF hm]
  apply card_le_card_of_injOn (degreeImage a t)
  · intro b hb
    have hadj := (mem_filter.mp hb).2
    have hne := graph_distinct S hadj
    apply (mem_positives S).mpr
    unfold degreeImage
    split
    · next h => exact ⟨by omega, by omega, S.add hts ((graph_down S h).mp hadj)⟩
    · have := hupper _ hb
      exact ⟨by omega, by omega, (graph_up S (by omega)).mp hadj⟩
  · intro b hb c hc he
    have := hupper b hb
    have := hupper c hc
    unfold degreeImage at he
    split_ifs at he <;> omega

/-- Reflection at the largest omitted neighbour of the Frobenius gap.
The codomain excludes the Frobenius gap itself. -/
theorem reflection (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F)
    (K : Vert) (hK : K ⊆ S.H) (ha : a ∈ nbr (S.H \ K) S.graph F)
    (hmax : ∀ c ∈ nbr (S.H \ K) S.graph F, c ≤ a) :
    degree (K.erase F) S.graph a ≤ degree (K.erase F) S.graph F := by
  obtain ⟨hag, hadj⟩ := mem_filter.mp ha
  have haF : a < F :=
    lt_of_le_of_ne (hm _ (mem_sdiff.mp hag).1) (graph_distinct S hadj).symm
  have below (b : ℕ) (hb : b ∈ nbr (K.erase F) S.graph a) : b < F := by
    obtain ⟨hne, hbK⟩ := mem_erase.mp (mem_filter.mp hb).1
    exact lt_of_le_of_ne (hm _ (hK hbK)) hne
  apply card_le_card_of_injOn (reflectGap F a)
  · intro b hb
    obtain ⟨hbq, hab⟩ := mem_filter.mp hb
    have hne := graph_distinct S hab
    have hbF := below _ hb
    unfold reflectGap
    split
    · next hba =>
      have hsum := S.add ((graph_down S haF).mp hadj) ((graph_down S hba).mp hab)
      rw [show F - a + (a - b) = F - b by omega] at hsum
      exact mem_filter.mpr ⟨hbq, (graph_down S hbF).mpr hsum⟩
    · let c := F + a - b
      have hac : a < c := by unfold c; omega
      have hcF : c < F := by unfold c; omega
      have hdiff : F - c ∉ S.H := by
        rw [show F - c = b - a by unfold c; omega]
        exact (graph_up S (by omega)).mp hab
      have hcg : c ∈ S.H := by
        have h := gap_sub S hF hdiff (Nat.sub_le _ _)
        rwa [show F - (F - c) = c by omega] at h
      have hFc := (graph_down S hcF).mpr hdiff
      have hcK : c ∈ K := by
        by_contra hn
        exact (not_le_of_gt hac) (hmax _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcg, hn⟩, hFc⟩))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hcF.ne, hcK⟩, hFc⟩
  · intro b hb c hc he
    exact reflectGap_injective (below b hb) (below c hc) he

/-- If no Frobenius neighbour is omitted, every omitted gap works. -/
theorem exchange_without_reflection (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F)
    (K : Vert) (hK : K ⊆ S.H) (hn : ¬ (nbr (S.H \ K) S.graph F).Nonempty)
    (ha : a ∈ S.H) :
    degree (K.erase F) S.graph a ≤ degree (K.erase F) S.graph F := by
  have hall : nbr S.H S.graph F ⊆ nbr (K.erase F) S.graph F := by
    intro b hb
    obtain ⟨hg, hed⟩ := mem_filter.mp hb
    have hbK : b ∈ K := by
      by_contra hnK
      exact hn ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg, hnK⟩, hed⟩⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(graph_distinct S hed).symm, hbK⟩, hed⟩
  calc
    _ ≤ degree S.H S.graph a :=
      card_le_card (filter_subset_filter _ (Subset.trans (erase_subset _ _) hK))
    _ ≤ degree S.H S.graph F := degree_maximal S hF hm ha
    _ ≤ _ := card_le_card hall

/-- The Frobenius exchange, in its exact local degree form. -/
theorem exchange (F : ℕ) (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F)
    (K : Vert) (hK : K ⊆ S.H) (hproper : K.card < S.H.card) (_hFK : F ∈ K) :
    ∃ a ∈ S.H, a ∉ K ∧ degree (K.erase F) S.graph a ≤ degree (K.erase F) S.graph F := by
  let D := nbr (S.H \ K) S.graph F
  by_cases hn : D.Nonempty
  · let a := D.max' hn
    have ha : a ∈ D := D.max'_mem hn
    obtain ⟨hag, hak⟩ := mem_sdiff.mp (mem_filter.mp ha).1
    exact ⟨a, hag, hak, reflection S hF hm K hK ha (fun c hc => D.le_max' c hc)⟩
  · obtain ⟨a, ha⟩ := sdiff_nonempty_of_card_lt_card hproper
    obtain ⟨hag, hak⟩ := mem_sdiff.mp ha
    exact ⟨a, hag, hak, exchange_without_reflection S hF hm K hK hn hag⟩

end Gap

/-! ## Reconstruction -/

/-!
# Simultaneous minimizers and the reconstruction formula

Filling the largest gap preserves adjacency on the surviving vertices.
For every smaller cardinality the exchange puts a minimum inside this
induced graph. Recursion on genus therefore proves equality with the
numerical prefix, even when the minimizing set is not unique.
-/
namespace Gap
open Finset

/-- Fill the largest gap. If either summand is the newly admitted element,
the sum is at least that element, hence no longer a gap. -/
def NS.fill (S : NS) (F : ℕ) (hm : ∀ a ∈ S.H, a ≤ F) : NS where
  H := S.H.erase F
  zero := fun h => S.zero (mem_erase.mp h).2
  add := by
    intro a b ha hb h
    obtain ⟨hne, hsum⟩ := mem_erase.mp h
    have := hm _ hsum
    exact S.add (fun ha' => ha (mem_erase.mpr ⟨by omega, ha'⟩))
      (fun hb' => hb (mem_erase.mpr ⟨by omega, hb'⟩)) hsum

theorem NS.fill_adjacency (S : NS) (F : ℕ) (hm : ∀ a ∈ S.H, a ≤ F)
    (a : ℕ) (ha : a ∈ (S.fill F hm).H) (b : ℕ) (hb : b ∈ (S.fill F hm).H) :
    (S.fill F hm).graph a b = S.graph a b := by
  obtain ⟨hna, hga⟩ := mem_erase.mp ha
  obtain ⟨hnb, hgb⟩ := mem_erase.mp hb
  have := hm _ hga
  have := hm _ hgb
  have hdiff : a - b + (b - a) ≠ F := by omega
  simp [NS.graph, NS.fill, mem_erase, hdiff]

theorem NS.fill_order (S : NS) {F : ℕ} (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F) :
    S.H.sort (· ≤ ·) = (S.fill F hm).H.sort (· ≤ ·) ++ [F] := by
  let L := (S.H.erase F).sort (· ≤ ·)
  have hn : (L ++ [F]).Nodup := by
    rw [List.nodup_append]
    exact ⟨sort_nodup _ _, by simp, by simp [L]; grind⟩
  have hs : List.Pairwise (· ≤ ·) (L ++ [F]) := by
    apply List.pairwise_append.mpr
    refine ⟨pairwise_sort _ _, by simp, ?_⟩
    intro a ha b hb
    obtain rfl : b = F := List.mem_singleton.mp hb
    exact hm _ (mem_erase.mp ((mem_sort _).mp ha)).2
  have he : (L ++ [F]).toFinset = S.H := by
    ext b
    simp [L]
    by_cases h : b = F
    · subst b; simp [hF]
    · simp [h]
  have h := (List.toFinset_sort (· ≤ ·) hn).mpr hs
  rw [he] at h
  exact h

theorem prefix_card (V : Vert) (k : ℕ) (hk : k ≤ V.card) :
    ((V.sort (· ≤ ·)).take k).toFinset.card = k := by
  rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, length_sort, min_eq_left hk]

theorem prefix_subset (V : Vert) (k : ℕ) :
    ((V.sort (· ≤ ·)).take k).toFinset ⊆ V := by
  intro a ha
  exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp ha))

theorem prefix_at (V : Vert) (i : ℕ) (hi : i < V.card) :
    ((V.sort (· ≤ ·)).take i).toFinset =
      V.filter (fun b => b < (V.sort (· ≤ ·))[i]'(by simpa using hi)) := by
  have hlen : i < (V.sort (· ≤ ·)).length := by simpa using hi
  ext b
  rw [List.mem_toFinset, List.mem_take_iff_getElem, mem_filter]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjl := (lt_min_iff.mp hj).2
    exact ⟨(mem_sort _).mp (List.getElem_mem hjl),
      V.sortedLT_sort.pairwise.rel_get_of_lt (a := ⟨j, hjl⟩) (b := ⟨i, hlen⟩) (lt_min_iff.mp hj).1⟩
  · rintro ⟨hb, hba⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).mpr hb)
    have hji : j < i := by
      by_contra hn
      have hle : i ≤ j := by omega
      exact (not_le_of_gt hba) ((V.pairwise_sort (· ≤ ·)).rel_get_of_le
        (a := ⟨i, hlen⟩) (b := ⟨j, hj⟩) hle)
    exact ⟨j, lt_min hji hj, rfl⟩

/-- Adding the next gap gives the closed prefix. -/
theorem prefix_insert (V : Vert) (i : ℕ) (hi : i < V.card) :
    ((V.sort (· ≤ ·)).take (i+1)).toFinset =
      insert ((V.sort (· ≤ ·))[i]'(by simpa using hi))
        ((V.sort (· ≤ ·)).take i).toFinset := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi)]
  ext b
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert, or_comm]

/-- The gap at list index i has one-based rank i+1. -/
theorem rank_at (V : Vert) (i : ℕ) (hi : i < V.card) :
    (V.filter (fun b => b ≤ (V.sort (· ≤ ·))[i]'(by simpa using hi))).card = i + 1 := by
  let a := (V.sort (· ≤ ·))[i]'(by simpa using hi)
  have ha : a ∈ V := (mem_sort _).mp (List.getElem_mem _)
  have he : V.filter (· ≤ a) = ((V.sort (· ≤ ·)).take (i+1)).toFinset := by
    rw [prefix_insert V i hi, prefix_at V i hi]
    change V.filter (· ≤ a) = insert a (V.filter (· < a))
    ext b
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hb, hle⟩
      exact (eq_or_lt_of_le hle).imp_right (fun h => ⟨hb, h⟩)
    · rintro (rfl | ⟨hb, h⟩)
      · exact ⟨ha, le_refl _⟩
      · exact ⟨hb, h.le⟩
  exact (congrArg Finset.card he).trans (prefix_card _ _ hi)

/-- The exchange with its original induced-edge conclusion, together with
the two facts needed to continue the induction on the smaller semigroup. -/
theorem exchange_edges (S : NS) (F : ℕ) (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F)
    (K : Vert) (hK : K ⊆ S.H) (hproper : K.card < S.H.card) (hFK : F ∈ K) :
    ∃ a ∈ S.H, a ∉ K ∧ insert a (K.erase F) ⊆ S.H.erase F ∧
      (insert a (K.erase F)).card = K.card ∧
      edges (insert a (K.erase F)) S.graph ≤ edges K S.graph := by
  obtain ⟨a, ha, hak, hd⟩ := exchange S F hF hm K hK hproper hFK
  have hne : a ≠ F := by rintro rfl; exact hak hFK
  have hsub := insert_subset (mem_erase.mpr ⟨hne, ha⟩) (erase_subset_erase F hK)
  have han : a ∉ K.erase F := fun h => hak (mem_erase.mp h).2
  refine ⟨a, ha, hak, hsub, ?_, ?_⟩
  · rw [card_insert_of_notMem han, card_erase_add_one hFK]
  · have hs := S.simple.subset (Subset.trans hsub (erase_subset _ _))
    have ht := S.simple.subset (insert_subset hF (Subset.trans (erase_subset F K) hK))
    have hi := edges_insert (notMem_erase F K) ht
    rw [insert_erase hFK] at hi
    rw [edges_insert han hs, hi]
    exact Nat.add_le_add_left hd _

theorem fill_edges (S : NS) (F : ℕ) (hm : ∀ a ∈ S.H, a ≤ F)
    (K : Vert) (hK : K ⊆ (S.fill F hm).H) :
    edges K (S.fill F hm).graph = edges K S.graph :=
  edges_congr (fun a ha b hb => S.fill_adjacency F hm a (hK ha) b (hK hb))

/-- The two inequalities are separate. One restricts the feasible family,
and the other exchanges a minimizer into the restricted family. -/
theorem profile_fill (S : NS) {F : ℕ} (hF : F ∈ S.H) (hm : ∀ a ∈ S.H, a ≤ F)
    (k : ℕ) (hk : k < S.H.card) :
    profile S.H S.graph k = profile (S.fill F hm).H (S.fill F hm).graph k := by
  let T := S.fill F hm
  have hcard : T.H.card + 1 = S.H.card := card_erase_add_one hF
  apply le_antisymm
  · obtain ⟨K, hK, hkc, he⟩ := profile_attain T.H T.graph k (by omega)
    rw [he, fill_edges S F hm K hK, ← hkc]
    exact profile_le (Subset.trans hK (erase_subset F S.H))
  · obtain ⟨K, hK, hkc, he⟩ := profile_attain S.H S.graph k hk.le
    rw [he]
    have aux (U : Vert) (hu : U ⊆ T.H) (huc : U.card = k) :
        profile T.H T.graph k ≤ edges U S.graph := by
      rw [← fill_edges S F hm U hu, ← huc]
      exact profile_le hu
    by_cases hFK : F ∈ K
    · obtain ⟨a, _, _, hsub, hsize, hle⟩ := exchange_edges S F hF hm K hK (by omega) hFK
      exact le_trans (aux _ hsub (hsize.trans hkc)) hle
    · exact aux K (subset_erase.mpr ⟨hK, hFK⟩) hkc

theorem profile_full (V : Vert) (G : Adj) : profile V G V.card = edges V G := by
  obtain ⟨K, hK, hkc, he⟩ := profile_attain V G V.card le_rfl
  rwa [eq_of_subset_of_card_le hK hkc.ge] at he

/-- Prefix extremality, with no numerical bound on the genus. The full
prefix case covers every genus, in particular zero. -/
theorem prefix_min (S : NS) (k : ℕ) (hk : k ≤ S.H.card) :
    profile S.H S.graph k = edges (((S.H.sort (· ≤ ·)).take k).toFinset) S.graph := by
  induction hg : S.H.card using Nat.strong_induction_on generalizing S with
  | ind g ih =>
    rcases eq_or_lt_of_le hk with heq | hlt
    · rw [heq, profile_full, List.take_of_length_le (by simp), sort_toFinset]
    have hn : S.H.Nonempty := card_pos.mp (by omega)
    let F := S.H.max' hn
    have hF : F ∈ S.H := S.H.max'_mem hn
    have hm : ∀ a ∈ S.H, a ≤ F := fun a ha => S.H.le_max' a ha
    let T := S.fill F hm
    have hcard : T.H.card + 1 = S.H.card := card_erase_add_one hF
    have hrec := ih T.H.card (by omega) T (by omega) rfl
    have hlen : k ≤ (T.H.sort (· ≤ ·)).length := by rw [length_sort]; omega
    rw [profile_fill S hF hm k hlt, hrec, S.fill_order hF hm,
      List.take_append_of_le_length hlen, fill_edges S F hm _ (prefix_subset T.H k)]

theorem profile_zero (S : NS) : profile S.H S.graph 0 = 0 := by
  rw [prefix_min S 0 (Nat.zero_le _)]
  simp [edges]

/-- Every retained neighbour is lower, and all lower neighbours are retained. -/
theorem degree_below (S : NS) (a : ℕ) (ha : a ∈ S.H) :
    degree (S.H.filter (· < a)) S.graph a = indeg S.H (forward S.graph) a := by
  unfold degree nbr indeg
  congr 1
  ext b
  simp only [mem_filter, forward, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  by_cases hb : b ∈ S.H
  · rw [S.simple.2 a ha b hb]
  · simp [hb]

/-- The nonnegative increment at the (i+1)-st gap is the numerical indegree.
The equation uses addition, so no truncation is hidden by natural subtraction. -/
theorem profile_succ (S : NS) (i : ℕ) (hi : i < S.H.card) :
    profile S.H S.graph (i+1) = profile S.H S.graph i +
      indeg S.H (forward S.graph) ((S.H.sort (· ≤ ·))[i]'(by simpa using hi)) := by
  let a := (S.H.sort (· ≤ ·))[i]'(by simpa using hi)
  have ha : a ∈ S.H := (mem_sort _).mp (List.getElem_mem _)
  have hs := S.simple.subset (insert_subset ha (filter_subset (· < a) S.H))
  have hn : a ∉ S.H.filter (· < a) := by simp
  rw [prefix_min S (i+1) hi, prefix_min S i hi.le, prefix_insert S.H i hi,
    prefix_at S.H i hi, edges_insert hn hs, degree_below S a ha]

theorem rank_indegree (S : NS) (i : ℕ) (hi : i < S.H.card) :
    (S.H.sort (· ≤ ·))[i]'(by simpa using hi) = i + 1 +
      indeg S.H (forward S.graph) ((S.H.sort (· ≤ ·))[i]'(by simpa using hi)) := by
  let a := (S.H.sort (· ≤ ·))[i]'(by simpa using hi)
  have ha : a ∈ S.H := (mem_sort _).mp (List.getElem_mem _)
  have h := lower S ha
  rw [rank_at S.H i hi, Nat.add_comm] at h
  exact h.symm

/-- Formula for the gap of one-based rank i+1. -/
theorem recovery (S : NS) (i : ℕ) (hi : i < S.H.card) :
    (S.H.sort (· ≤ ·))[i]'(by simpa using hi) =
      i + 1 + (profile S.H S.graph (i+1) - profile S.H S.graph i) := by
  rw [profile_succ S i hi, Nat.add_sub_cancel_left]
  exact rank_indegree S i hi

/-- The closed sum for the simultaneous minima. All list indices appearing
in the sum are in range under the displayed hypothesis. -/
theorem prefix_sum (S : NS) (k : ℕ) (hk : k ≤ S.H.card) :
    profile S.H S.graph k =
      ∑ i ∈ range k, (((S.H.sort (· ≤ ·))[i]?).getD 0 - (i+1)) := by
  induction k with
  | zero => simp [profile_zero]
  | succ k ih =>
    have hlen : k < (S.H.sort (· ≤ ·)).length := by rw [length_sort]; omega
    rw [sum_range_succ, List.getElem?_eq_getElem hlen, Option.getD_some,
      profile_succ S k hk, ih (by omega)]
    have := rank_indegree S k hk
    omega

end Gap

/-! ## Isomorphism -/

/-! No numerical ordering is required of an isomorphism. Its two maps can
take arbitrary values outside the displayed finite domains. -/
namespace Gap
open Finset
variable {V W U : Vert} {G J O : Adj}

structure Iso (V : Vert) (G : Adj) (W : Vert) (J : Adj) where
  f : ℕ → ℕ
  g : ℕ → ℕ
  to_mem : ∀ a ∈ V, f a ∈ W
  from_mem : ∀ b ∈ W, g b ∈ V
  left : ∀ a ∈ V, g (f a) = a
  right : ∀ b ∈ W, f (g b) = b
  adj : ∀ a ∈ V, ∀ b ∈ V, G a b = J (f a) (f b)

namespace Iso
variable (e : Iso V G W J)

def symm : Iso W J V G where
  f := e.g
  g := e.f
  to_mem := e.from_mem
  from_mem := e.to_mem
  left := e.right
  right := e.left
  adj := by
    intro a ha b hb
    rw [e.adj _ (e.from_mem _ ha) _ (e.from_mem _ hb), e.right _ ha, e.right _ hb]

theorem bij : Set.BijOn e.f V W := by
  refine ⟨fun _ h => e.to_mem _ h, ?_, fun b hb => ⟨e.g b, e.from_mem _ hb, e.right _ hb⟩⟩
  intro a ha b hb he
  exact (e.left a ha).symm.trans ((congrArg e.g he).trans (e.left b hb))

theorem card (e : Iso V G W J) : V.card = W.card :=
  card_nbij e.f e.to_mem e.bij.2.1 e.bij.2.2

theorem simple (e : Iso V G W J) (hs : Simple W J) : Simple V G := by
  constructor
  · intro a ha
    rw [e.adj _ ha _ ha, hs.1 _ (e.to_mem _ ha)]
  · intro a ha b hb
    rw [e.adj _ ha _ hb, e.adj _ hb _ ha, hs.2 _ (e.to_mem _ ha) _ (e.to_mem _ hb)]

theorem image_sub (h : U ⊆ V) : U.image e.f ⊆ W := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact e.to_mem a (h ha)

def restrict (h : U ⊆ V) : Iso U G (U.image e.f) J where
  f := e.f
  g := e.g
  to_mem := fun _ ha => mem_image_of_mem _ ha
  from_mem := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    rwa [e.left _ (h ha)]
  left := fun a ha => e.left a (h ha)
  right := fun b hb => e.right b (e.image_sub h hb)
  adj := fun a ha b hb => e.adj a (h ha) b (h hb)

/-- Pull back an orientation from the target graph. -/
def pull (O : Adj) : Adj := fun a b => O (e.f a) (e.f b)

theorem orient (h : Orient W J O) : Orient V G (e.pull O) := by
  intro a ha b hb
  rw [e.adj a ha b hb]
  exact h _ (e.to_mem _ ha) _ (e.to_mem _ hb)

theorem trans (h : Trans W O) : Trans V (e.pull O) :=
  fun _ ha _ hb _ hc => h _ (e.to_mem _ ha) _ (e.to_mem _ hb) _ (e.to_mem _ hc)

theorem indeg_pull (O : Adj) (a : ℕ) : indeg V (e.pull O) a = indeg W O (e.f a) := by
  simp only [indeg, card_filter]
  exact sum_nbij e.f e.to_mem e.bij.2.1 e.bij.2.2 (fun _ _ => rfl)

theorem edges_eq (e : Iso V G W J) (hs : Simple W J) : edges V G = edges W J := by
  rw [← sum_indeg (e.simple hs) (e.orient (forward_orient hs))]
  exact sum_nbij e.f e.to_mem e.bij.2.1 e.bij.2.2 (fun a _ => e.indeg_pull _ a)

theorem le_profile (e : Iso V G W J) (hs : Simple W J) (k : ℕ) (hk : k ≤ V.card) :
    profile W J k ≤ profile V G k := by
  obtain ⟨U,hu,hc,he⟩ := profile_attain V G k hk
  have hh := e.image_sub hu
  rw [he, (e.restrict hu).edges_eq (hs.subset hh), ← hc, (e.restrict hu).card]
  exact profile_le hh

theorem profile_eq (e : Iso V G W J) (hs : Simple W J) (k : ℕ) :
    profile V G k = profile W J k := by
  by_cases hk : k ≤ V.card
  · exact le_antisymm (e.symm.le_profile (e.simple hs) k (e.card ▸ hk)) (e.le_profile hs k hk)
  · have hkw : ¬ k ≤ W.card := e.card ▸ hk
    rw [profile, profile, dif_neg hk, dif_neg hkw]
end Iso

/-- Adjacency-only reconstruction by the minimum induced-edge profile. -/
def recover (V : Vert) (G : Adj) : List ℕ :=
  (List.range V.card).map fun i => i + 1 + (profile V G (i+1) - profile V G i)

theorem recover_correct (S : NS) (e : Iso V G S.H S.graph) :
    recover V G = S.H.sort (· ≤ ·) := by
  unfold recover
  simp only [e.card, e.profile_eq S.simple]
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  exact (recovery S i (by simpa using hi)).symm

theorem uniqueness (S T : NS) (e : Iso S.H S.graph T.H T.graph) : S = T := by
  have h : S.H.sort (· ≤ ·) = T.H.sort (· ≤ ·) := by
    rw [← recover_correct T e]
    unfold recover
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map, List.getElem_range]
    exact recovery S i (by simpa using hi)
  have he : S.H = T.H := by simpa using congrArg List.toFinset h
  cases S; cases T
  simp_all

end Gap

/-! ## Statement -/

/-! The original problem on subsets of the natural numbers.
An arbitrary equivalence of the two gap types is allowed. -/
namespace Gap

def Numerical (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

abbrev Missing (S : Set ℕ) := {a : ℕ // a ∉ S}

/-- Coerce to the integers before taking either signed difference. -/
def Adjacent (S : Set ℕ) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a : ℤ) - b).natAbs ∈ S

theorem either_direction (S : Set ℕ) (a b : ℕ) :
    Adjacent S a b ↔ a ≠ b ∧
      (∃ s ∈ S, (a : ℤ) - b = s ∨ (b : ℤ) - a = s) := by
  constructor
  · rintro ⟨hne,hs⟩
    exact ⟨hne, _, hs, by omega⟩
  · rintro ⟨hne, s, hs, h⟩
    exact ⟨hne, by rwa [show ((a : ℤ) - b).natAbs = s by omega]⟩

noncomputable def model (S : Set ℕ) (h : Numerical S) : NS where
  H := h.2.2.toFinset
  zero := by simpa using h.1
  add := by
    intro a b ha hb
    simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at *
    exact h.2.1 a ha b hb

variable {S T : Set ℕ}

@[simp] theorem missing_iff (h : Numerical S) (a : ℕ) : a ∈ (model S h).H ↔ a ∉ S :=
  h.2.2.mem_toFinset

theorem graph_iff (h : Numerical S) (a b : ℕ) :
    (model S h).graph a b = true ↔ Adjacent S a b := by
  simp only [NS.graph, decide_eq_true_eq, missing_iff, not_not, Adjacent]
  rw [show ((a : ℤ) - b).natAbs = a - b + (b - a) by omega]

/-- Extend a map by an arbitrary default away from its domain. -/
noncomputable def extendMap (e : Missing S ≃ Missing T) (a : ℕ) : ℕ := by
  classical
  exact if h : a ∉ S then e ⟨a,h⟩ else 0

@[simp] theorem extend_eq (e : Missing S ≃ Missing T) (a : Missing S) :
    extendMap e a.val = (e a).val := by
  simp [extendMap, a.property]

theorem extend_mem (e : Missing S ≃ Missing T) {a : ℕ} (h : a ∉ S) :
    extendMap e a ∉ T := by
  rw [show extendMap e a = (e ⟨a,h⟩).val from extend_eq e ⟨a,h⟩]
  exact (e ⟨a,h⟩).property

theorem extend_left (e : Missing S ≃ Missing T) {a : ℕ} (h : a ∉ S) :
    extendMap e.symm (extendMap e a) = a := by
  rw [show extendMap e a = (e ⟨a,h⟩).val from extend_eq e ⟨a,h⟩, extend_eq, Equiv.symm_apply_apply]

noncomputable def modelIso (hS : Numerical S) (hT : Numerical T) (e : Missing S ≃ Missing T)
    (hadj : ∀ a b : Missing S, Adjacent S a b ↔ Adjacent T (e a) (e b)) :
    Iso (model S hS).H (model S hS).graph (model T hT).H (model T hT).graph where
  f := extendMap e
  g := extendMap e.symm
  to_mem := fun _ ha => (missing_iff hT _).mpr (extend_mem e ((missing_iff hS _).mp ha))
  from_mem := fun _ ha => (missing_iff hS _).mpr (extend_mem e.symm ((missing_iff hT _).mp ha))
  left := fun _ ha => extend_left e ((missing_iff hS _).mp ha)
  right := fun _ ha => extend_left e.symm ((missing_iff hT _).mp ha)
  adj := by
    intro a ha b hb
    let x : Missing S := ⟨a,(missing_iff hS _).mp ha⟩
    let y : Missing S := ⟨b,(missing_iff hS _).mp hb⟩
    apply Bool.eq_iff_iff.mpr
    rw [graph_iff, graph_iff, show extendMap e a = (e x).val from extend_eq e x,
      show extendMap e b = (e y).val from extend_eq e y]
    exact hadj x y

/-- All genera, arbitrary cofinite additive submonoids, arbitrary vertex bijections. -/
theorem original (S T : Set ℕ) (hS : Numerical S) (hT : Numerical T)
    (e : Missing S ≃ Missing T)
    (hadj : ∀ a b : Missing S, Adjacent S a b ↔ Adjacent T (e a) (e b)) :
    S = T := by
  have he := uniqueness _ _ (modelIso hS hT e hadj)
  ext a
  apply not_iff_not.mp
  rw [← missing_iff hS, ← missing_iff hT, he]

/-- The negative answer, with the hypotheses and edge test expanded. -/
theorem no_counterexample :
    ¬ ∃ S T : Set ℕ,
      (0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite) ∧
      (0 ∈ T ∧ (∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) ∧ Tᶜ.Finite) ∧ S ≠ T ∧
      ∃ e : {a : ℕ // a ∉ S} ≃ {b : ℕ // b ∉ T}, ∀ a b : {a : ℕ // a ∉ S},
        (a.val ≠ b.val ∧ ((a.val : ℤ) - b.val).natAbs ∈ S) ↔
        ((e a).val ≠ (e b).val ∧ (((e a).val : ℤ) - (e b).val).natAbs ∈ T) := by
  rintro ⟨S,T,hS,hT,hne,e,h⟩
  exact hne (original S T hS hT e h)
end Gap

#print axioms Gap.original
