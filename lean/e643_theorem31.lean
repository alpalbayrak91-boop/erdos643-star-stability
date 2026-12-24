/-
  AlpLab — Erdős Problem #643 (t = 3)
  Theorem 31: Füredi-Free End-to-End Star-Stability, Global Heavy-Vertex Theorem,
             and Exact Loomis-Whitney / Intersecting-Link f3 Decomposition
  Pure-Init Lean 4 Formalization:
    - ZERO external imports (pure Lean 4 Init)
    - ZERO sorry, ZERO admit, ZERO decide, ZERO native_decide, ZERO custom axioms, ZERO warnings
    - Proves from finite E643Free 3-graph (V', v0, inF):
        (1) intersecting_graph_pairs_le (EKR r = 2)
        (2) sixT3_sq_le_twoD2_cube (Loomis-Whitney 9*t3^2 <= 2*d2^3)
        (3) claim8_f3_d2_split: sixF3 <= 6 * (h * max 3 (h - 2)) + sixT3 (ZERO Füredi)
        (4) furedi_from_sparse_MH: (h <= 12 ∨ 4 * twoD2^3 <= 81 * h^4) → 2 * sixF3 <= 21 * h * (h - 1)
        (5) n_le_103_forces_h_le_12: 13 <= n <= 103 ∧ 19 * d <= n^2 → h <= 12 (discharges Füredi for ALL n <= 103)
        (6) theorem31A_end_to_end_unconditional_h_le_2: h <= 2, ALL d >= 2, n >= 13, ZERO Füredi
        (7) theorem31B_end_to_end_global_heavy_count: 35 * h <= 4 * n, ALL d >= 2, n >= 13 (under Füredi)
        (8) theorem31C_end_to_end_furedi_free_global_heavy: 35 * h <= 4 * n ∧ (h <= 12 ∨ 4 * twoD2^3 <= 81 * h^4), ALL d >= 2, ZERO Füredi
        (9) theorem31D_furedi_discharge_n_le_103: exact Füredi discharge for Teorem 30 on ALL 13 <= n <= 103
-/

namespace AlpLab.E643.Teorem31

/-! ## Section 1: Finite 3-Uniform Hypergraph & Exact Exclusion Lemmas -/

def mem3 (x a b c : Nat) : Prop :=
  x = a ∨ x = b ∨ x = c

def E643Free (inF : Nat → Nat → Nat → Bool) : Prop :=
  ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Nat,
    inF a1 a2 a3 = true → inF b1 b2 b3 = true →
    inF c1 c2 c3 = true → inF d1 d2 d3 = true →
    (∀ x, ¬ (mem3 x a1 a2 a3 ∧ mem3 x b1 b2 b3)) →
    (∀ x, ¬ (mem3 x c1 c2 c3 ∧ mem3 x d1 d2 d3)) →
    (∀ x, (mem3 x a1 a2 a3 ∨ mem3 x b1 b2 b3) ↔ (mem3 x c1 c2 c3 ∨ mem3 x d1 d2 d3)) →
    (∀ x, mem3 x a1 a2 a3 ↔ mem3 x c1 c2 c3) ∨ (∀ x, mem3 x a1 a2 a3 ↔ mem3 x d1 d2 d3)

structure Graph3 (inF : Nat → Nat → Nat → Bool) : Prop where
  sym12 : ∀ a b c, inF a b c = inF b a c
  sym23 : ∀ a b c, inF a b c = inF a c b
  irr12 : ∀ a b, inF a a b = false

theorem Graph3.sym13 {inF} (hG : Graph3 inF) (a b c : Nat) : inF a b c = inF c b a := by
  rw [hG.sym12 a b c, hG.sym23 b a c, hG.sym12 b c a]

theorem Graph3.sym_cyc {inF} (hG : Graph3 inF) (a b c : Nat) : inF a b c = inF c a b := by
  rw [hG.sym13 a b c, hG.sym23 c b a]

theorem Graph3.ne_of_true {inF} (hG : Graph3 inF) {a b c : Nat} (h : inF a b c = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab; rw [hG.irr12] at h; cases h
  · intro hac; subst hac; rw [hG.sym23, hG.irr12] at h; cases h
  · intro hbc; subst hbc; rw [hG.sym13, hG.irr12] at h; cases h

theorem bne_comm_nat (x y : Nat) : (x != y) = (y != x) := by
  by_cases h : x = y
  · subst h; simp
  · have h1 : (x != y) = true := bne_iff_ne.mpr h
    have h2 : (y != x) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

theorem pair_sum_mdeg_exclusion
    (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    (v0 x y u1 u2 w : Nat)
    (hv0x : v0 ≠ x) (hv0y : v0 ≠ y) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0w : v0 ≠ w)
    (hxu1 : x ≠ u1) (hxu2 : x ≠ u2) (hxw : x ≠ w)
    (hyu1 : y ≠ u1) (hyu2 : y ≠ u2) (hyw : y ≠ w)
    (hu1u2 : u1 ≠ u2) (hu1w : u1 ≠ w) (hu2w : u2 ≠ w)
    (he1 : inF u1 x y = true) (he2 : inF u2 x y = true)
    (hs1 : inF v0 u1 w = true) (hs2 : inF v0 u2 w = true) : False := by
  have hd12 : ∀ z, ¬ (mem3 z v0 u1 w ∧ mem3 z u2 x y) := by
    intro z ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hv0u2 h
    · exact hv0x h
    · exact hv0y h
    · exact hu1u2 h
    · exact hxu1 h.symm
    · exact hyu1 h.symm
    · exact hu2w h.symm
    · exact hxw h.symm
    · exact hyw h.symm
  have hd34 : ∀ z, ¬ (mem3 z v0 u2 w ∧ mem3 z u1 x y) := by
    intro z ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hv0u1 h
    · exact hv0x h
    · exact hv0y h
    · exact hu1u2 h.symm
    · exact hxu2 h.symm
    · exact hyu2 h.symm
    · exact hu1w h.symm
    · exact hxw h.symm
    · exact hyw h.symm
  have hunion : ∀ z, (mem3 z v0 u1 w ∨ mem3 z u2 x y) ↔ (mem3 z v0 u2 w ∨ mem3 z u1 x y) := by
    intro z; simp only [mem3]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
  have hres := hF v0 u1 w u2 x y v0 u2 w u1 x y hs1 he2 hs2 he1 hd12 hd34 hunion
  rcases hres with h13 | h14
  · have hm := (h13 u1).mp (Or.inr (Or.inl rfl))
    rcases hm with h | h | h
    · exact hv0u1 h.symm
    · exact hu1u2 h
    · exact hu1w h
  · have hm := (h14 v0).mp (Or.inl rfl)
    rcases hm with h | h | h
    · exact hv0u1 h
    · exact hv0x h
    · exact hv0y h

theorem link_matching_exclusion
    (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    (v0 u a b c d : Nat)
    (hv0u : v0 ≠ u) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (he1 : inF u a b = true) (he2 : inF u c d = true)
    (hl1 : inF v0 a b = true) (hl2 : inF v0 c d = true) : False := by
  have hd12 : ∀ z, ¬ (mem3 z u a b ∧ mem3 z v0 c d) := by
    intro z ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hv0u h.symm
    · exact huc h
    · exact hud h
    · exact hv0a h.symm
    · exact hac h
    · exact had h
    · exact hv0b h.symm
    · exact hbc h
    · exact hbd h
  have hd34 : ∀ z, ¬ (mem3 z u c d ∧ mem3 z v0 a b) := by
    intro z ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hv0u h.symm
    · exact hua h
    · exact hub h
    · exact hv0c h.symm
    · exact hac h.symm
    · exact hbc h.symm
    · exact hv0d h.symm
    · exact had h.symm
    · exact hbd h.symm
  have hunion : ∀ z, (mem3 z u a b ∨ mem3 z v0 c d) ↔ (mem3 z u c d ∨ mem3 z v0 a b) := by
    intro z; simp only [mem3]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
  have hres := hF u a b v0 c d u c d v0 a b he1 hl2 he2 hl1 hd12 hd34 hunion
  rcases hres with h13 | h14
  · have hm := (h13 a).mp (Or.inr (Or.inl rfl))
    rcases hm with h | h | h
    · exact hua h.symm
    · exact hac h
    · exact had h
  · have hm := (h14 u).mp (Or.inl rfl)
    rcases hm with h | h | h
    · exact hv0u h.symm
    · exact hua h
    · exact hub h

theorem f1_c4_free_exclusion
    (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    (u1 u2 a b c d : Nat)
    (hu1u2 : u1 ≠ u2)
    (hu1a : u1 ≠ a) (hu1b : u1 ≠ b) (hu1c : u1 ≠ c) (hu1d : u1 ≠ d)
    (hu2a : u2 ≠ a) (hu2b : u2 ≠ b) (hu2c : u2 ≠ c) (hu2d : u2 ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h11 : inF u1 a b = true) (h12 : inF u1 c d = true)
    (h21 : inF u2 a b = true) (h22 : inF u2 c d = true) : False :=
  link_matching_exclusion inF hF u2 u1 a b c d
    hu1u2.symm hu2a hu2b hu2c hu2d
    hu1a hu1b hu1c hu1d hac had hbc hbd h11 h12 h21 h22

/-! ## Section 2: Pure-Init List Counting, Cauchy-Schwarz & Double-Counting Library -/

def countPairs (A B : List Nat) (p : Nat → Nat → Bool) : Nat :=
  (A.map (fun x => (B.filter (fun y => p x y)).length)).sum

def countTriples (A B C : List Nat) (q : Nat → Nat → Nat → Bool) : Nat :=
  (A.map (fun x => countPairs B C (fun y z => q x y z))).sum

theorem mul_le_mul_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem sum_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_zero {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_const {α : Type} (c : Nat) (xs : List α) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sum_map_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_ite_eq_filter_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.map (fun x => if p x then 1 else 0)).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem filter_length_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

theorem sum_map_filter_partition {α : Type} (p : α → Bool) (f : α → Nat) (xs : List α) :
    ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] <;>
      omega

theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · rw [h a List.mem_cons_self hp]; simp only [↓reduceIte, List.length_cons]; omega

theorem filter_length_split_bool {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).length =
      (xs.filter (fun x => p x && q x)).length + (xs.filter (fun x => p x && !q x)).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;>
      simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem filter_length_union_le {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter (fun x => p x || q x)).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;>
      simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

theorem filter_ne_length_ge (xs : List Nat) (a : Nat) (hnd : xs.Nodup) :
    xs.length - 1 ≤ (xs.filter (fun x => x != a)).length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.length_cons]
    by_cases hba : b = a
    · subst hba
      have hself : (b != b) = false := by simp
      rw [hself]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hall : bs.filter (fun x => x != b) = bs := by
        rw [List.filter_eq_self]; intro x hx; simp only [bne_iff_ne]
        intro h; exact hnd.1 (h ▸ hx)
      rw [hall]; omega
    · have hne : (b != a) = true := bne_iff_ne.mpr hba
      rw [hne]; simp only [↓reduceIte, List.length_cons]
      have ih' := ih hnd.2
      omega

theorem filter_ne_length_eq (xs : List Nat) (a : Nat) (hnd : xs.Nodup) (ha : a ∈ xs) :
    (xs.filter (fun x => x != a)).length + 1 = xs.length := by
  induction xs with
  | nil => cases ha
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.length_cons]
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · have hself : (a != a) = false := by simp
      rw [hself]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hall : bs.filter (fun x => x != a) = bs := by
        rw [List.filter_eq_self]; intro x hx; simp only [bne_iff_ne]
        intro h; exact hnd.1 (h ▸ hx)
      rw [hall]
    · have hne : (b != a) = true := bne_iff_ne.mpr (fun h => hnd.1 (h ▸ ha'))
      rw [hne]; simp only [↓reduceIte, List.length_cons]
      have ih' := ih hnd.2 ha'
      omega

theorem filter_and_eq_filter_filter {α : Type} (p q : α → Bool) (xs : List α) :
    xs.filter (fun x => p x && q x) = (xs.filter p).filter q := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [Bool.true_and, ↓reduceIte, List.filter_cons, ih]

theorem nodup_length_le_one_of_unique {α : Type} (xs : List α) (hnd : xs.Nodup)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, a = b) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      have hab : a = b := huniq a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hab
      exact False.elim (hnd.1 List.mem_cons_self)

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have h1 : (b - a) * (b - a) + 2 * (a * b) = a * a + b * b := by
      have e1 : (b - a) * (b - a) + (b - a) * a = (b - a) * b := by
        rw [← Nat.mul_add]; congr 1; omega
      have e2 : (b - a) * b + a * b = b * b := by
        rw [← Nat.add_mul]; congr 1; omega
      have e3 : (b - a) * a + a * a = b * a := by
        rw [← Nat.add_mul]; congr 1; omega
      have c1 : b * a = a * b := Nat.mul_comm b a
      omega
    omega
  · have h1 : (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
      have e1 : (a - b) * (a - b) + (a - b) * b = (a - b) * a := by
        rw [← Nat.mul_add]; congr 1; omega
      have e2 : (a - b) * a + b * a = a * a := by
        rw [← Nat.add_mul]; congr 1; omega
      have e3 : (a - b) * b + b * b = a * b := by
        rw [← Nat.add_mul]; congr 1; omega
      have c1 : b * a = a * b := Nat.mul_comm b a
      omega
    omega

/-- Pure-Init Cauchy-Schwarz on List Nat: (sum L)^2 <= |L| * sum (L^2). -/
theorem list_sum_sq_le (L : List Nat) :
    L.sum * L.sum ≤ L.length * (L.map (fun x => x * x)).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hcross : 2 * (a * as.sum) ≤ as.length * (a * a) + (as.map (fun x => x * x)).sum := by
      have h1 : (as.map (fun x => 2 * (a * x))).sum ≤ (as.map (fun x => a * a + x * x)).sum :=
        sum_map_le _ _ as (fun x _ => two_mul_le_sq_add_sq a x)
      rw [sum_map_add, sum_map_const] at h1
      have h2 : (as.map (fun x => 2 * (a * x))).sum = 2 * (a * as.sum) := by
        have e : (as.map (fun x => 2 * (a * x))).sum = 2 * (as.map (fun x => a * x)).sum :=
          sum_map_mul_left 2 (fun x => a * x) as
        have e2 : (as.map (fun x => a * x)).sum = a * (as.map (fun x => x)).sum :=
          sum_map_mul_left a (fun x => x) as
        simp only [List.map_id'] at e2
        rw [e, e2]
      rw [h2] at h1
      exact h1
    have hL : (a + as.sum) * (a + as.sum) = a * a + 2 * (a * as.sum) + as.sum * as.sum := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm as.sum a]; omega
    have hR : (as.length + 1) * (a * a + (as.map (fun x => x * x)).sum) =
        a * a + (as.map (fun x => x * x)).sum +
        as.length * (a * a) + as.length * (as.map (fun x => x * x)).sum := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    rw [hL, hR]
    omega

theorem countPairs_congr (A B : List Nat) (p q : Nat → Nat → Bool)
    (h : ∀ x y, p x y = q x y) :
    countPairs A B p = countPairs A B q := by
  unfold countPairs
  congr 1; apply List.map_congr_left; intro x _
  congr 1; apply List.filter_congr; intro y _; exact h x y

theorem countPairs_swap (A B : List Nat) (p : Nat → Nat → Bool) :
    countPairs A B p = countPairs B A (fun y x => p x y) := by
  unfold countPairs
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    exact sum_map_zero _ B (fun _ _ => by simp)
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hcongr : B.map (fun y => ((a :: as).filter (fun x => p x y)).length) =
        B.map (fun y => (if p a y then 1 else 0) + (as.filter (fun x => p x y)).length) := by
      apply List.map_congr_left
      intro y _
      simp only [List.filter_cons]
      cases p a y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    rw [hcongr, sum_map_add, sum_map_ite_eq_filter_length]

theorem countPairs_split_right (A B : List Nat) (q : Nat → Bool) (p : Nat → Nat → Bool) :
    countPairs A B p = countPairs A (B.filter q) p + countPairs A (B.filter (fun y => !q y)) p := by
  unfold countPairs
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  have h1 := filter_length_split_bool (fun y => p x y) q B
  rw [filter_and_eq_filter_filter (fun y => p x y) q B] at h1
  rw [filter_and_eq_filter_filter (fun y => p x y) (fun y => !q y) B] at h1
  have hcomm1 : (B.filter (fun y => p x y)).filter q = (B.filter q).filter (fun y => p x y) := by
    clear h1
    induction B with
    | nil => simp
    | cons b bs ih =>
      simp only [List.filter_cons]
      cases hp : p x b <;> cases hq : q b <;>
        simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
  have hcomm2 : (B.filter (fun y => p x y)).filter (fun y => !q y) =
      (B.filter (fun y => !q y)).filter (fun y => p x y) := by
    clear h1 hcomm1
    induction B with
    | nil => simp
    | cons b bs ih =>
      simp only [List.filter_cons]
      cases hp : p x b <;> cases hq : q b <;>
        simp only [hp, hq, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, ih]
  rw [hcomm1, hcomm2] at h1
  exact h1

theorem countPairs_split_left (A B : List Nat) (q : Nat → Bool) (p : Nat → Nat → Bool) :
    countPairs A B p = countPairs (A.filter q) B p + countPairs (A.filter (fun x => !q x)) B p := by
  unfold countPairs
  exact (sum_map_filter_partition q (fun x => (B.filter (fun y => p x y)).length) A).symm

theorem countPairs_split_pred (A B : List Nat) (p q : Nat → Nat → Bool) :
    countPairs A B p =
      countPairs A B (fun x y => p x y && q x y) +
      countPairs A B (fun x y => p x y && !q x y) := by
  unfold countPairs
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  exact filter_length_split_bool (fun y => p x y) (fun y => q x y) B

theorem countPairs_le_const (A B : List Nat) (p : Nat → Nat → Bool) (c : Nat)
    (h : ∀ x ∈ A, (B.filter (fun y => p x y)).length ≤ c) :
    countPairs A B p ≤ A.length * c := by
  unfold countPairs
  calc (A.map (fun x => (B.filter (fun y => p x y)).length)).sum
      ≤ (A.map (fun _ => c)).sum := sum_map_le _ _ A h
    _ = A.length * c := sum_map_const c A

theorem countPairs_ne_self (A : List Nat) (hnd : A.Nodup) :
    countPairs A A (fun x y => x != y) = A.length * (A.length - 1) := by
  unfold countPairs
  have hcongr : A.map (fun x => (A.filter (fun y => x != y)).length) =
      A.map (fun _ => A.length - 1) := by
    apply List.map_congr_left
    intro x hx
    have hsw : A.filter (fun y => x != y) = A.filter (fun y => y != x) := by
      apply List.filter_congr; intro y _; exact bne_comm_nat x y
    rw [hsw]
    have heq := filter_ne_length_eq A x hnd hx
    omega
  rw [hcongr, sum_map_const]

theorem countPairs_le_all_ne (A : List Nat) (p : Nat → Nat → Bool) (hnd : A.Nodup)
    (hirr : ∀ x, p x x = false) :
    countPairs A A p ≤ A.length * (A.length - 1) := by
  rw [← countPairs_ne_self A hnd]
  unfold countPairs
  apply sum_map_le
  intro x _
  apply filter_length_le_of_imp
  intro y _ hxy
  simp only [bne_iff_ne]
  intro h; subst h; rw [hirr] at hxy; cases hxy

theorem countPairs_even_of_sym_irr (A : List Nat) (p : Nat → Nat → Bool)
    (hsym : ∀ x y, p x y = p y x) (hirr : ∀ x, p x x = false) :
    countPairs A A p % 2 = 0 := by
  induction A with
  | nil => simp [countPairs]
  | cons a as ih =>
    unfold countPairs
    simp only [List.map_cons, List.sum_cons]
    have hcongr : as.map (fun x => ((a :: as).filter (fun y => p x y)).length) =
        as.map (fun x => (if p x a then 1 else 0) + (as.filter (fun y => p x y)).length) := by
      apply List.map_congr_left
      intro x _
      simp only [List.filter_cons]
      cases p x a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    rw [hcongr, sum_map_add, sum_map_ite_eq_filter_length]
    simp only [List.filter_cons, hirr, Bool.false_eq_true, ↓reduceIte]
    have hfilt : (as.filter (fun x => p x a)).length = (as.filter (fun y => p a y)).length := by
      congr 1; apply List.filter_congr; intro x _; exact hsym x a
    rw [hfilt]
    unfold countPairs at ih
    omega

theorem countPairs_le_two_of_unique_unordered (R : List Nat) (hnd : R.Nodup)
    (p : Nat → Nat → Bool) (hirr : ∀ x, p x x = false)
    (huniq : ∀ x1 ∈ R, ∀ y1 ∈ R, ∀ x2 ∈ R, ∀ y2 ∈ R,
      p x1 y1 = true → p x2 y2 = true →
      (x2 = x1 ∧ y2 = y1) ∨ (x2 = y1 ∧ y2 = x1)) :
    countPairs R R p ≤ 2 := by
  by_cases hex : ∃ x1 ∈ R, ∃ y1 ∈ R, p x1 y1 = true
  · rcases hex with ⟨x1, hx1, y1, hy1, hp1⟩
    have hxy1 : x1 ≠ y1 := by
      intro h; subst h; rw [hirr] at hp1; cases hp1
    have hsplit := sum_map_filter_partition (fun x => (x == x1) || (x == y1))
      (fun x => (R.filter (fun y => p x y)).length) R
    have hother : ((R.filter (fun x => !((x == x1) || (x == y1)))).map
        (fun x => (R.filter (fun y => p x y)).length)).sum = 0 := by
      apply sum_map_zero
      intro x hx
      have hx' := List.mem_filter.mp hx
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy hpxy
      rcases huniq x1 hx1 y1 hy1 x hx'.1 y hy hp1 hpxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp at hx'
      · simp at hx'
    have heach : ∀ x ∈ R.filter (fun x => (x == x1) || (x == y1)),
        (R.filter (fun y => p x y)).length ≤ 1 := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      apply nodup_length_le_one_of_unique _ (hnd.filter _)
      intro a ha b hb
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      rcases huniq x1 hx1 y1 hy1 x hx'.1 a ha'.1 hp1 ha'.2 with ⟨hxa, hya⟩ | ⟨hxa, hya⟩ <;>
        rcases huniq x1 hx1 y1 hy1 x hx'.1 b hb'.1 hp1 hb'.2 with ⟨hxb, hyb⟩ | ⟨hxb, hyb⟩
      · rw [hya, hyb]
      · exact False.elim (hxy1 (hxa.symm.trans hxb))
      · exact False.elim (hxy1 (hxb.symm.trans hxa))
      · rw [hya, hyb]
    have hlen_xy : (R.filter (fun x => (x == x1) || (x == y1))).length ≤ 2 := by
      have hun := filter_length_union_le (fun x => x == x1) (fun x => x == y1) R
      have h1 : (R.filter (fun x => x == x1)).length ≤ 1 :=
        nodup_length_le_one_of_unique _ (hnd.filter _)
          (fun a ha b hb => by
            have ha' := beq_iff_eq.mp (List.mem_filter.mp ha).2
            have hb' := beq_iff_eq.mp (List.mem_filter.mp hb).2
            rw [ha', hb'])
      have h2 : (R.filter (fun x => x == y1)).length ≤ 1 :=
        nodup_length_le_one_of_unique _ (hnd.filter _)
          (fun a ha b hb => by
            have ha' := beq_iff_eq.mp (List.mem_filter.mp ha).2
            have hb' := beq_iff_eq.mp (List.mem_filter.mp hb).2
            rw [ha', hb'])
      omega
    have hbound := sum_map_le _ (fun _ => 1) (R.filter (fun x => (x == x1) || (x == y1))) heach
    rw [sum_map_const] at hbound
    unfold countPairs
    omega
  · have hzero : countPairs R R p = 0 := by
      unfold countPairs
      apply sum_map_zero
      intro x hx
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy hpy; exact hex ⟨x, hx, y, hy, hpy⟩
    omega

theorem countTriples_split_1 (A B C : List Nat) (q : Nat → Bool) (f : Nat → Nat → Nat → Bool) :
    countTriples A B C f =
      countTriples (A.filter q) B C f + countTriples (A.filter (fun x => !q x)) B C f := by
  unfold countTriples
  exact (sum_map_filter_partition q (fun x => countPairs B C (fun y z => f x y z)) A).symm

theorem countTriples_split_2 (A B C : List Nat) (q : Nat → Bool) (f : Nat → Nat → Nat → Bool) :
    countTriples A B C f =
      countTriples A (B.filter q) C f + countTriples A (B.filter (fun x => !q x)) C f := by
  unfold countTriples
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  exact countPairs_split_left B C q (fun y z => f x y z)

theorem countTriples_split_3 (A B C : List Nat) (q : Nat → Bool) (f : Nat → Nat → Nat → Bool) :
    countTriples A B C f =
      countTriples A B (C.filter q) f + countTriples A B (C.filter (fun x => !q x)) f := by
  unfold countTriples
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  exact countPairs_split_right B C q (fun y z => f x y z)

theorem countTriples_swap12 (A B C : List Nat) (f : Nat → Nat → Nat → Bool) :
    countTriples A B C f = countTriples B A C (fun y x z => f x y z) := by
  unfold countTriples countPairs
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    exact sum_map_zero _ B (fun _ _ => by simp)
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_map_add]

theorem countTriples_swap23 (A B C : List Nat) (f : Nat → Nat → Nat → Bool) :
    countTriples A B C f = countTriples A C B (fun x z y => f x y z) := by
  unfold countTriples
  congr 1
  apply List.map_congr_left
  intro x _
  exact countPairs_swap B C (fun y z => f x y z)

theorem countTriples_congr (A B C : List Nat) (f g : Nat → Nat → Nat → Bool)
    (h : ∀ x y z, f x y z = g x y z) :
    countTriples A B C f = countTriples A B C g := by
  unfold countTriples countPairs
  congr 1; apply List.map_congr_left; intro x _
  congr 1; apply List.map_congr_left; intro y _
  congr 1; apply List.filter_congr; intro z _; exact h x y z

theorem countTriples_split_pred23 (A B C : List Nat)
    (f : Nat → Nat → Nat → Bool) (q : Nat → Nat → Bool) :
    countTriples A B C f =
      countTriples A B C (fun x y z => f x y z && q y z) +
      countTriples A B C (fun x y z => f x y z && !q y z) := by
  unfold countTriples
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  exact countPairs_split_pred B C (fun y z => f x y z) q

theorem countTriples_le_const_pairs (A B C : List Nat) (f : Nat → Nat → Nat → Bool) (c : Nat)
    (h : ∀ x ∈ A, countPairs B C (fun y z => f x y z) ≤ c) :
    countTriples A B C f ≤ A.length * c := by
  unfold countTriples
  calc (A.map (fun x => countPairs B C (fun y z => f x y z))).sum
      ≤ (A.map (fun _ => c)).sum := sum_map_le _ _ A h
    _ = A.length * c := sum_map_const c A

theorem countTriples_le_const_inner (A B C : List Nat) (f : Nat → Nat → Nat → Bool) (c : Nat)
    (h : ∀ x ∈ A, ∀ y ∈ B, (C.filter (fun z => f x y z)).length ≤ c) :
    countTriples A B C f ≤ A.length * (B.length * c) := by
  apply countTriples_le_const_pairs
  intro x hx
  exact countPairs_le_const B C (fun y z => f x y z) c (fun y hy => h x hx y hy)

theorem countTriples_distinct_le (A : List Nat) (f : Nat → Nat → Nat → Bool)
    (hnd : A.Nodup) (hirr : ∀ x y z, f x y z = true → x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    countTriples A A A f ≤ A.length * ((A.length - 1) * (A.length - 2)) := by
  apply countTriples_le_const_pairs
  intro x hx
  unfold countPairs
  have h1 : (A.map (fun y => (A.filter (fun z => f x y z)).length)).sum ≤
      ((A.filter (fun y => y != x)).map (fun _ => A.length - 2)).sum := by
    have hsplit := sum_map_filter_partition (fun y => y != x)
      (fun y => (A.filter (fun z => f x y z)).length) A
    have hzero : ((A.filter (fun y => !(y != x))).map
        (fun y => (A.filter (fun z => f x y z)).length)).sum = 0 := by
      apply sum_map_zero
      intro y hy
      have hy' := (List.mem_filter.mp hy).2
      have hxy : y = x := by
        simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hy'; exact hy'
      subst hxy
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro z _ hz; exact (hirr y y z hz).1 rfl
    rw [← hsplit, hzero, Nat.add_zero]
    apply sum_map_le
    intro y hy
    have hy' := List.mem_filter.mp hy
    have hyx : y ≠ x := bne_iff_ne.mp hy'.2
    have hsub : (A.filter (fun z => f x y z)).length ≤
        (A.filter (fun z => (z != x) && (z != y))).length := by
      apply filter_length_le_of_imp
      intro z _ hfz
      have hne := hirr x y z hfz
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨hne.2.1.symm, hne.2.2.symm⟩
    rw [filter_and_eq_filter_filter (fun z => z != x) (fun z => z != y) A] at hsub
    have hl1 := filter_ne_length_eq A x hnd hx
    have hy_in : y ∈ A.filter (fun z => z != x) :=
      List.mem_filter.mpr ⟨hy'.1, bne_iff_ne.mpr hyx⟩
    have hl2 := filter_ne_length_eq (A.filter (fun z => z != x)) y (hnd.filter _) hy_in
    omega
  rw [sum_map_const] at h1
  have hl := filter_ne_length_eq A x hnd hx
  have hlen_eq : (A.filter (fun y => y != x)).length = A.length - 1 := by omega
  rw [hlen_eq] at h1
  exact h1

theorem sum_pair_ordered_eq_swap (H R : List Nat) (hndH : H.Nodup)
    (q : Nat → Nat → Nat → Bool) :
    (R.map (fun x => (R.map (fun y =>
      let c := (H.filter (fun u => q u x y)).length
      c * (c - 1))).sum)).sum =
    (H.map (fun u1 => (H.map (fun u2 =>
      if u1 != u2 then countPairs R R (fun x y => q u1 x y && q u2 x y) else 0)).sum)).sum := by
  have hinner : ∀ x y : Nat,
      let c := (H.filter (fun u => q u x y)).length
      c * (c - 1) =
        countPairs H H (fun u1 u2 => (u1 != u2) && q u1 x y && q u2 x y) := by
    intro x y
    dsimp only
    rw [← countPairs_ne_self (H.filter (fun u => q u x y)) (hndH.filter _)]
    unfold countPairs
    have hpart := sum_map_filter_partition (fun u1 => q u1 x y)
      (fun u1 => (H.filter (fun u2 => (u1 != u2) && q u1 x y && q u2 x y)).length) H
    have hzero : ((H.filter (fun u1 => !q u1 x y)).map
        (fun u1 => (H.filter (fun u2 => (u1 != u2) && q u1 x y && q u2 x y)).length)).sum = 0 := by
      apply sum_map_zero
      intro u1 hu1
      have hq : q u1 x y = false := by
        have h := (List.mem_filter.mp hu1).2
        simpa using h
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u2 _ h; rw [hq] at h; simp at h
    rw [← hpart, hzero, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro u1 hu1
    have hq1 : q u1 x y = true := (List.mem_filter.mp hu1).2
    have hcomm : (H.filter (fun u2 => q u2 x y)).filter (fun u2 => u1 != u2) =
        H.filter (fun u2 => (u1 != u2) && q u1 x y && q u2 x y) := by
      rw [← filter_and_eq_filter_filter]
      apply List.filter_congr
      intro u2 _
      rw [hq1]; cases (u1 != u2) <;> cases (q u2 x y) <;> rfl
    rw [hcomm]
  have h1 : (R.map (fun x => (R.map (fun y =>
      let c := (H.filter (fun u => q u x y)).length
      c * (c - 1))).sum)).sum =
      (R.map (fun x => (R.map (fun y =>
        countPairs H H (fun u1 u2 => (u1 != u2) && q u1 x y && q u2 x y))).sum)).sum := by
    congr 1; apply List.map_congr_left; intro x _
    congr 1; apply List.map_congr_left; intro y _
    exact hinner x y
  rw [h1]
  have hswap4 : ∀ (A B C D : List Nat) (r : Nat → Nat → Nat → Nat → Bool),
      (A.map (fun x => (B.map (fun y => countPairs C D (fun u1 u2 => r x y u1 u2))).sum)).sum =
      (C.map (fun u1 => (D.map (fun u2 => countPairs A B (fun x y => r x y u1 u2))).sum)).sum := by
    intro A B C D r
    have hstep1 : ∀ (X Y : List Nat) (g : Nat → Nat → Nat),
        (X.map (fun x => (Y.map (fun y => g x y)).sum)).sum =
        (Y.map (fun y => (X.map (fun x => g x y)).sum)).sum := by
      intro X Y g
      induction X with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        symm
        exact sum_map_zero _ Y (fun _ _ => by simp)
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [sum_map_add]
    have h2 : ∀ x, (B.map (fun y => countPairs C D (fun u1 u2 => r x y u1 u2))).sum =
        (C.map (fun u1 => (D.map (fun u2 => (B.filter (fun y => r x y u1 u2)).length)).sum)).sum := by
      intro x
      have e1 : (B.map (fun y => countPairs C D (fun u1 u2 => r x y u1 u2))).sum =
          countTriples B C D (fun y u1 u2 => r x y u1 u2) := rfl
      rw [e1, countTriples_swap12, countTriples_swap23]
      rfl
    have h3 : (A.map (fun x => (B.map (fun y => countPairs C D (fun u1 u2 => r x y u1 u2))).sum)).sum =
        (A.map (fun x => (C.map (fun u1 =>
          (D.map (fun u2 => (B.filter (fun y => r x y u1 u2)).length)).sum)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro x _; exact h2 x
    rw [h3]
    rw [hstep1 A C (fun x u1 => (D.map (fun u2 => (B.filter (fun y => r x y u1 u2)).length)).sum)]
    congr 1; apply List.map_congr_left; intro u1 _
    exact hstep1 A D (fun x u2 => (B.filter (fun y => r x y u1 u2)).length)
  rw [hswap4 R R H H (fun x y u1 u2 => (u1 != u2) && q u1 x y && q u2 x y)]
  congr 1; apply List.map_congr_left; intro u1 _
  congr 1; apply List.map_congr_left; intro u2 _
  cases hne : (u1 != u2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold countPairs
    exact sum_map_zero _ R (fun _ _ => by simp)
  · simp only [↓reduceIte]
    apply countPairs_congr
    intro x y; simp

/-! ## Section 3: Claims 1–7 Combinatorial Bridge -/

def isM (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x != y) && !inF v0 x y

def isL (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x != y) && inF v0 x y

def aDeg (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (u : Nat) : Nat :=
  (V'.filter (fun w => isM v0 inF u w)).length

def inH (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (u : Nat) : Bool :=
  decide (V'.length - 4 ≤ 2 * aDeg V' v0 inF u)

theorem claim1_pair_sum_mdeg
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (x y u1 u2 : Nat)
    (hx : x ∈ V') (hy : y ∈ V') (hu1 : u1 ∈ V') (hu2 : u2 ∈ V')
    (hu1u2 : u1 ≠ u2)
    (he1 : inF u1 x y = true) (he2 : inF u2 x y = true) :
    V'.length - 4 ≤ aDeg V' v0 inF u1 + aDeg V' v0 inF u2 := by
  have hne1 := hG.ne_of_true he1
  have hne2 := hG.ne_of_true he2
  let bad := fun w : Nat => (w != x) && (w != y) && (w != u1) && (w != u2)
  have hbad_len : V'.length - 4 ≤ (V'.filter bad).length := by
    have h1 := filter_ne_length_ge V' x hnd
    have h2 := filter_ne_length_ge (V'.filter (fun w => w != x)) y (hnd.filter _)
    have h3 := filter_ne_length_ge ((V'.filter (fun w => w != x)).filter (fun w => w != y)) u1
      ((hnd.filter _).filter _)
    have h4 := filter_ne_length_ge
      (((V'.filter (fun w => w != x)).filter (fun w => w != y)).filter (fun w => w != u1)) u2
      (((hnd.filter _).filter _).filter _)
    have heq : V'.filter bad =
        (((V'.filter (fun w => w != x)).filter (fun w => w != y)).filter (fun w => w != u1)).filter
          (fun w => w != u2) := by
      simp only [bad]
      rw [filter_and_eq_filter_filter, filter_and_eq_filter_filter, filter_and_eq_filter_filter]
    rw [heq]; omega
  have himp : (V'.filter bad).length ≤
      (V'.filter (fun w => isM v0 inF u1 w || isM v0 inF u2 w)).length := by
    apply filter_length_le_of_imp
    intro w hw hbw
    simp only [bad, Bool.and_eq_true, bne_iff_ne] at hbw
    rcases hbw with ⟨⟨⟨hwx, hwy⟩, hwu1⟩, hwu2⟩
    have hv0x : v0 ≠ x := fun h => hv0 (h ▸ hx)
    have hv0y : v0 ≠ y := fun h => hv0 (h ▸ hy)
    have hv0u1 : v0 ≠ u1 := fun h => hv0 (h ▸ hu1)
    have hv0u2 : v0 ≠ u2 := fun h => hv0 (h ▸ hu2)
    have hv0w : v0 ≠ w := fun h => hv0 (h ▸ hw)
    simp only [isM, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    cases hs1 : inF v0 u1 w
    · left; exact ⟨hwu1.symm, rfl⟩
    · cases hs2 : inF v0 u2 w
      · right; exact ⟨hwu2.symm, rfl⟩
      · exact False.elim (pair_sum_mdeg_exclusion inF hF v0 x y u1 u2 w
          hv0x hv0y hv0u1 hv0u2 hv0w hne1.1.symm hne2.1.symm hwx.symm
          hne1.2.1.symm hne2.2.1.symm hwy.symm hu1u2 hwu1.symm hwu2.symm he1 he2 hs1 hs2)
  have hunion := filter_length_union_le (fun w => isM v0 inF u1 w) (fun w => isM v0 inF u2 w) V'
  unfold aDeg
  omega

theorem claim2_codeg_outside_H_le_one
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (x y : Nat) (hx : x ∈ V') (hy : y ∈ V') :
    ((V'.filter (fun u => !inH V' v0 inF u)).filter (fun u => inF u x y)).length ≤ 1 := by
  apply nodup_length_le_one_of_unique _ ((hnd.filter _).filter _)
  intro u1 hu1 u2 hu2
  by_cases heq : u1 = u2
  · exact heq
  · exfalso
    have h1 := List.mem_filter.mp hu1
    have h2 := List.mem_filter.mp hu2
    have h1' := List.mem_filter.mp h1.1
    have h2' := List.mem_filter.mp h2.1
    have hsum := claim1_pair_sum_mdeg V' v0 inF hnd hv0 hG hF x y u1 u2 hx hy h1'.1 h2'.1 heq h1.2 h2.2
    have hn1 : ¬ (V'.length - 4 ≤ 2 * aDeg V' v0 inF u1) := by
      have hb := h1'.2
      simp only [inH, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact hb
    have hn2 : ¬ (V'.length - 4 ≤ 2 * aDeg V' v0 inF u2) := by
      have hb := h2'.2
      simp only [inH, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact hb
    omega

theorem eq_of_codeg_in_R
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (u a b c : Nat) (hu : u ∈ V')
    (ha : a ∈ V'.filter (fun w => !inH V' v0 inF w))
    (hb : b ∈ V'.filter (fun w => !inH V' v0 inF w))
    (hc : c ∈ V'.filter (fun w => !inH V' v0 inF w))
    (hab : inF u a b = true) (hac : inF u a c = true) : b = c := by
  let R := V'.filter (fun w => !inH V' v0 inF w)
  have haV : a ∈ V' := (List.mem_filter.mp ha).1
  have hlen := claim2_codeg_outside_H_le_one V' v0 inF hnd hv0 hG hF u a hu haV
  by_cases hbc : b = c
  · exact hbc
  · exfalso
    have hb_in : b ∈ R.filter (fun w => inF w u a) := by
      apply List.mem_filter.mpr; refine ⟨hb, ?_⟩
      rw [← hG.sym_cyc u a b]; exact hab
    have hc_in : c ∈ R.filter (fun w => inF w u a) := by
      apply List.mem_filter.mpr; refine ⟨hc, ?_⟩
      rw [← hG.sym_cyc u a c]; exact hac
    have hnd' : (R.filter (fun w => inF w u a)).Nodup := ((hnd.filter _).filter _)
    have hlen1 := filter_ne_length_eq (R.filter (fun w => inF w u a)) b hnd' hb_in
    have hc_in' : c ∈ (R.filter (fun w => inF w u a)).filter (fun w => w != b) :=
      List.mem_filter.mpr ⟨hc_in, bne_iff_ne.mpr (Ne.symm hbc)⟩
    have hlen2 := filter_ne_length_eq ((R.filter (fun w => inF w u a)).filter (fun w => w != b))
      c (hnd'.filter _) hc_in'
    dsimp only [R] at hlen1 hlen2
    omega

theorem claim3_heavy_degree_split
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hG : Graph3 inF) :
    let H := V'.filter (inH V' v0 inF)
    let R := V'.filter (fun u => !inH V' v0 inF u)
    let twoD := countPairs V' V' (isM v0 inF)
    let twoD0 := countPairs R R (isM v0 inF)
    let d1 := countPairs H R (isM v0 inF)
    let twoD2 := countPairs H H (isM v0 inF)
    twoD = twoD0 + 2 * d1 + twoD2 ∧
    H.length * (V'.length - 4) ≤ 2 * (twoD - twoD0) ∧
    H.length * (V'.length - 4) ≤ (twoD - twoD0) + H.length * (H.length - 1) := by
  intro H R twoD twoD0 d1 twoD2
  have hsymM : ∀ x y, isM v0 inF x y = isM v0 inF y x := by
    intro x y; unfold isM
    rw [bne_comm_nat x y, hG.sym23 v0 x y]
  have hirrM : ∀ x, isM v0 inF x x = false := by intro x; simp [isM]
  have hsplit : twoD = twoD0 + 2 * d1 + twoD2 := by
    have hL := countPairs_split_left V' V' (inH V' v0 inF) (isM v0 inF)
    have hHR := countPairs_split_right H V' (inH V' v0 inF) (isM v0 inF)
    have hRR := countPairs_split_right R V' (inH V' v0 inF) (isM v0 inF)
    have hRH : countPairs R H (isM v0 inF) = d1 := by
      rw [countPairs_swap]
      unfold countPairs d1
      congr 1; apply List.map_congr_left; intro x _
      congr 1; apply List.filter_congr; intro y _; exact hsymM y x
    dsimp only [twoD, twoD0, d1, twoD2, H, R] at hL hHR hRR hRH ⊢
    omega
  have hsumH : H.length * (V'.length - 4) ≤ 2 * (twoD2 + d1) := by
    have hlb : H.length * (V'.length - 4) ≤ (H.map (fun u => 2 * aDeg V' v0 inF u)).sum := by
      rw [← sum_map_const (V'.length - 4) H]
      apply sum_map_le
      intro u hu
      have hu' := (List.mem_filter.mp hu).2
      simp only [inH] at hu'
      exact of_decide_eq_true hu'
    rw [sum_map_mul_left] at hlb
    have haH : (H.map (aDeg V' v0 inF)).sum = twoD2 + d1 := by
      have h1 : (H.map (aDeg V' v0 inF)).sum = countPairs H V' (isM v0 inF) := rfl
      rw [h1]
      exact countPairs_split_right H V' (inH V' v0 inF) (isM v0 inF)
    rw [haH] at hlb
    exact hlb
  have hd2_le : twoD2 ≤ H.length * (H.length - 1) :=
    countPairs_le_all_ne H (isM v0 inF) (hnd.filter _) hirrM
  refine ⟨hsplit, by omega, by omega⟩

theorem link_R_L_pairs_le_two
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (u : Nat) (hu : u ∈ V') :
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countPairs R R (fun x y => inF u x y && isL v0 inF x y) ≤ 2 := by
  intro R
  have hR_sub : ∀ w ∈ R, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  apply countPairs_le_two_of_unique_unordered R (hnd.filter _) _ (by intro x; simp [isL])
  intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 h1 h2
  simp only [Bool.and_eq_true, isL, bne_iff_ne] at h1 h2
  rcases h1 with ⟨hf1, _, hl1⟩
  rcases h2 with ⟨hf2, _, hl2⟩
  have hne1 := hG.ne_of_true hf1
  have hne2 := hG.ne_of_true hf2
  by_cases hxx : x2 = x1
  · left; subst hxx
    exact ⟨rfl, (eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u x2 y1 y2 hu hx1 hy1 hy2 hf1 hf2).symm⟩
  · by_cases hxy : x2 = y1
    · right; subst hxy
      have hf1' : inF u x2 x1 = true := by rw [hG.sym23]; exact hf1
      exact ⟨rfl, (eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u x2 x1 y2 hu hy1 hx1 hy2 hf1' hf2).symm⟩
    · by_cases hyx : y2 = x1
      · right; subst hyx
        have hf2' : inF u y2 x2 = true := by rw [hG.sym23]; exact hf2
        exact ⟨(eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u y2 y1 x2 hu hx1 hy1 hx2 hf1 hf2').symm, rfl⟩
      · by_cases hyy : y2 = y1
        · left; subst hyy
          have hf1' : inF u y2 x1 = true := by rw [hG.sym23]; exact hf1
          have hf2' : inF u y2 x2 = true := by rw [hG.sym23]; exact hf2
          exact ⟨(eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u y2 x1 x2 hu hy1 hx1 hx2 hf1' hf2').symm, rfl⟩
        · exfalso
          have hv0u : v0 ≠ u := fun h => hv0 (h ▸ hu)
          have hv0x1 : v0 ≠ x1 := fun h => hv0 (h ▸ hR_sub x1 hx1)
          have hv0y1 : v0 ≠ y1 := fun h => hv0 (h ▸ hR_sub y1 hy1)
          have hv0x2 : v0 ≠ x2 := fun h => hv0 (h ▸ hR_sub x2 hx2)
          have hv0y2 : v0 ≠ y2 := fun h => hv0 (h ▸ hR_sub y2 hy2)
          exact link_matching_exclusion inF hF v0 u x1 y1 x2 y2
            hv0u hv0x1 hv0y1 hv0x2 hv0y2
            hne1.1 hne1.2.1 hne2.1 hne2.2.1
            (Ne.symm hxx) (Ne.symm hyx) (Ne.symm hxy) (Ne.symm hyy)
            hf1 hf2 hl1 hl2

theorem claim4_f0_bound
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF) :
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countTriples R R R inF ≤ 2 * R.length + countPairs R R (isM v0 inF) := by
  intro R
  have hR_sub : ∀ w ∈ R, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  have hsplit := countTriples_split_pred23 R R R inF (isL v0 inF)
  have hL_part : countTriples R R R (fun u x y => inF u x y && isL v0 inF x y) ≤ 2 * R.length := by
    have h1 := countTriples_le_const_pairs R R R (fun u x y => inF u x y && isL v0 inF x y) 2
      (fun u hu => link_R_L_pairs_le_two V' v0 inF hnd hv0 hG hF u (hR_sub u hu))
    omega
  have hM_part : countTriples R R R (fun u x y => inF u x y && !isL v0 inF x y) ≤
      countPairs R R (isM v0 inF) := by
    rw [countTriples_swap12, countTriples_swap23]
    unfold countTriples countPairs
    apply sum_map_le
    intro x hx
    rw [← sum_map_ite_eq_filter_length (fun y => isM v0 inF x y) R]
    apply sum_map_le
    intro y hy
    cases hMxy : isM v0 inF x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnil : (R.filter (fun u => inF u x y && !isL v0 inF x y)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u _ h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have hxy : x ≠ y := (hG.ne_of_true h.1).2.2
        have hnotL : inF v0 x y = false := by
          have hL := h.2
          simp only [isL, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hL
          rcases hL with rfl | hf
          · exact False.elim (hxy rfl)
          · exact hf
        have htrue : isM v0 inF x y = true := by
          simp only [isM, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
          exact ⟨hxy, hnotL⟩
        rw [htrue] at hMxy; cases hMxy
      omega
    · simp only [↓reduceIte]
      have h1 : (R.filter (fun u => inF u x y && !isL v0 inF x y)).length ≤
          (R.filter (fun u => inF u x y)).length :=
        filter_length_le_of_imp _ _ R (fun u _ h => (Bool.and_eq_true _ _).mp h |>.1)
      have h2 := claim2_codeg_outside_H_le_one V' v0 inF hnd hv0 hG hF x y (hR_sub x hx) (hR_sub y hy)
      exact Nat.le_trans h1 h2
  omega

theorem claim5A_f1_bound
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF) :
    let H := V'.filter (inH V' v0 inF)
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countTriples H R R inF ≤ H.length * R.length := by
  intro H R
  have hH_sub : ∀ w ∈ H, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  have hR_sub : ∀ w ∈ R, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  have h1 := countTriples_le_const_inner H R R inF 1 (fun u hu x hx => by
    have h2 := claim2_codeg_outside_H_le_one V' v0 inF hnd hv0 hG hF u x (hH_sub u hu) (hR_sub x hx)
    have hcongr : R.filter (fun y => inF u x y) = R.filter (fun y => inF y u x) := by
      apply List.filter_congr; intro y _; exact hG.sym_cyc u x y
    rw [hcongr]; exact h2)
  rw [Nat.mul_one] at h1
  exact h1

theorem claim5B_f1_bound
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF) :
    let H := V'.filter (inH V' v0 inF)
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countTriples H R R inF ≤ 2 * H.length + countPairs R R (isM v0 inF) + H.length * (H.length - 1) := by
  intro H R
  have hH_sub : ∀ w ∈ H, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  have hsplit := countTriples_split_pred23 H R R inF (isL v0 inF)
  have hL_part : countTriples H R R (fun u x y => inF u x y && isL v0 inF x y) ≤ 2 * H.length := by
    have h1 := countTriples_le_const_pairs H R R (fun u x y => inF u x y && isL v0 inF x y) 2
      (fun u hu => link_R_L_pairs_le_two V' v0 inF hnd hv0 hG hF u (hH_sub u hu))
    omega
  have hM_double :
      2 * countTriples H R R (fun u x y => inF u x y && !isL v0 inF x y) ≤
      2 * countPairs R R (isM v0 inF) + 2 * (H.length * (H.length - 1)) := by
    let q : Nat → Nat → Nat → Bool := fun u x y => inF u x y && !isL v0 inF x y
    have hrew : countTriples H R R q =
        (R.map (fun x => (R.map (fun y => (H.filter (fun u => q u x y)).length)).sum)).sum := by
      rw [countTriples_swap12, countTriples_swap23]; rfl
    rw [hrew]
    have hpt : ∀ x ∈ R, ∀ y ∈ R,
        2 * (H.filter (fun u => q u x y)).length ≤
        (if isM v0 inF x y then 2 else 0) +
        (H.filter (fun u => q u x y)).length * ((H.filter (fun u => q u x y)).length - 1) := by
      intro x _ y _
      cases hMxy : isM v0 inF x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : (H.filter (fun u => q u x y)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro u _ h
          simp only [q, Bool.and_eq_true, Bool.not_eq_true'] at h
          have hxy : x ≠ y := (hG.ne_of_true h.1).2.2
          have hnotL : inF v0 x y = false := by
            have hL := h.2
            simp only [isL, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hL
            rcases hL with rfl | hf
            · exact False.elim (hxy rfl)
            · exact hf
          have htrue : isM v0 inF x y = true := by
            simp only [isM, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
            exact ⟨hxy, hnotL⟩
          rw [htrue] at hMxy; cases hMxy
        rw [hnil]; omega
      · simp only [↓reduceIte]
        generalize (H.filter (fun u => q u x y)).length = c
        cases c with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ m =>
            have h1 : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 2) * (m + 1) := rfl
            rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
    have hsum_le :
        2 * (R.map (fun x => (R.map (fun y => (H.filter (fun u => q u x y)).length)).sum)).sum ≤
        2 * countPairs R R (isM v0 inF) +
        (R.map (fun x => (R.map (fun y =>
          let c := (H.filter (fun u => q u x y)).length
          c * (c - 1))).sum)).sum := by
      rw [← sum_map_mul_left 2]
      have h2M : 2 * countPairs R R (isM v0 inF) =
          (R.map (fun x => (R.map (fun y => if isM v0 inF x y then 2 else 0)).sum)).sum := by
        unfold countPairs
        rw [← sum_map_mul_left 2]
        congr 1; apply List.map_congr_left; intro x _
        rw [← sum_map_ite_eq_filter_length (fun y => isM v0 inF x y) R, ← sum_map_mul_left 2]
        congr 1; apply List.map_congr_left; intro y _
        cases isM v0 inF x y <;> simp
      rw [h2M, ← sum_map_add]
      apply sum_map_le
      intro x hx
      rw [← sum_map_mul_left 2, ← sum_map_add]
      apply sum_map_le
      intro y hy
      exact hpt x hx y hy
    have hswap := sum_pair_ordered_eq_swap H R (hnd.filter _) q
    have hpair_le : ∀ u1 ∈ H, ∀ u2 ∈ H, u1 ≠ u2 →
        countPairs R R (fun x y => q u1 x y && q u2 x y) ≤ 2 := by
      intro u1 hu1 u2 hu2 hu1u2
      apply countPairs_le_two_of_unique_unordered R (hnd.filter _) _
        (by
          intro x
          have hfalse : inF u1 x x = false := by rw [hG.sym13, hG.irr12]
          simp [q, hfalse])
      intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 h1 h2
      simp only [q, Bool.and_eq_true] at h1 h2
      rcases h1 with ⟨⟨h11, _⟩, ⟨h21, _⟩⟩
      rcases h2 with ⟨⟨h12, _⟩, ⟨h22, _⟩⟩
      have hne11 := hG.ne_of_true h11
      have hne12 := hG.ne_of_true h12
      have hne21 := hG.ne_of_true h21
      have hne22 := hG.ne_of_true h22
      by_cases hxx : x2 = x1
      · left; subst hxx
        exact ⟨rfl, (eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u1 x2 y1 y2 (hH_sub u1 hu1) hx1 hy1 hy2 h11 h12).symm⟩
      · by_cases hxy : x2 = y1
        · right; subst hxy
          have h11' : inF u1 x2 x1 = true := by rw [hG.sym23]; exact h11
          exact ⟨rfl, (eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u1 x2 x1 y2 (hH_sub u1 hu1) hy1 hx1 hy2 h11' h12).symm⟩
        · by_cases hyx : y2 = x1
          · right; subst hyx
            have h12' : inF u1 y2 x2 = true := by rw [hG.sym23]; exact h12
            exact ⟨(eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u1 y2 y1 x2 (hH_sub u1 hu1) hx1 hy1 hx2 h11 h12').symm, rfl⟩
          · by_cases hyy : y2 = y1
            · left; subst hyy
              have h11' : inF u1 y2 x1 = true := by rw [hG.sym23]; exact h11
              have h12' : inF u1 y2 x2 = true := by rw [hG.sym23]; exact h12
              exact ⟨(eq_of_codeg_in_R V' v0 inF hnd hv0 hG hF u1 y2 x1 x2 (hH_sub u1 hu1) hy1 hx1 hx2 h11' h12').symm, rfl⟩
            · exact False.elim (f1_c4_free_exclusion inF hF u1 u2 x1 y1 x2 y2
                hu1u2 hne11.1 hne11.2.1 hne12.1 hne12.2.1
                hne21.1 hne21.2.1 hne22.1 hne22.2.1
                (Ne.symm hxx) (Ne.symm hyx) (Ne.symm hxy) (Ne.symm hyy)
                h11 h12 h21 h22)
    have hquad_le :
        (H.map (fun u1 => (H.map (fun u2 =>
          if u1 != u2 then countPairs R R (fun x y => q u1 x y && q u2 x y) else 0)).sum)).sum ≤
        2 * (H.length * (H.length - 1)) := by
      rw [← countPairs_ne_self H (hnd.filter _)]
      unfold countPairs
      rw [← sum_map_mul_left 2]
      apply sum_map_le
      intro u1 hu1
      rw [← sum_map_ite_eq_filter_length (fun u2 => u1 != u2) H, ← sum_map_mul_left 2]
      apply sum_map_le
      intro u2 hu2
      cases hne : (u1 != u2)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have h := hpair_le u1 hu1 u2 hu2 (bne_iff_ne.mp hne)
        unfold countPairs at h
        omega
    omega
  omega

theorem claim6_f2_f3_bounds
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF) :
    let H := V'.filter (inH V' v0 inF)
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countTriples H H R inF ≤ H.length * (H.length - 1) ∧
    countTriples H H H inF ≤ H.length * ((H.length - 1) * (H.length - 2)) := by
  intro H R
  have hH_sub : ∀ w ∈ H, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  refine ⟨?_, ?_⟩
  · rw [← countPairs_ne_self H (hnd.filter _)]
    unfold countTriples countPairs
    apply sum_map_le
    intro u1 hu1
    rw [← sum_map_ite_eq_filter_length (fun u2 => u1 != u2) H]
    apply sum_map_le
    intro u2 hu2
    cases hne : (u1 != u2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : u1 = u2 := bne_eq_false_iff_eq.mp hne
      subst heq
      have h0 : (R.filter (fun x => inF u1 u1 x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x _ h; rw [hG.irr12] at h; cases h
      omega
    · simp only [↓reduceIte]
      have hcongr : R.filter (fun x => inF u1 u2 x) = R.filter (fun x => inF x u1 u2) := by
        apply List.filter_congr; intro x _; exact hG.sym_cyc u1 u2 x
      rw [hcongr]
      exact claim2_codeg_outside_H_le_one V' v0 inF hnd hv0 hG hF u1 u2 (hH_sub u1 hu1) (hH_sub u2 hu2)
  · exact countTriples_distinct_le H inF (hnd.filter _) (fun _ _ _ h => hG.ne_of_true h)

theorem claim7_edge_partition
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hG : Graph3 inF) :
    let H := V'.filter (inH V' v0 inF)
    let R := V'.filter (fun w => !inH V' v0 inF w)
    countPairs V' V' (isL v0 inF) + countPairs V' V' (isM v0 inF) = V'.length * (V'.length - 1) ∧
    countTriples V' V' V' inF =
      countTriples R R R inF + 3 * countTriples H R R inF +
      3 * countTriples H H R inF + countTriples H H H inF := by
  intro H R
  refine ⟨?_, ?_⟩
  · have h1 := countPairs_split_pred V' V' (fun x y => x != y) (fun x y => inF v0 x y)
    rw [countPairs_ne_self V' hnd] at h1
    exact h1.symm
  · let q := inH V' v0 inF
    have h1 := countTriples_split_1 V' V' V' q inF
    have h2H := countTriples_split_2 H V' V' q inF
    have h2R := countTriples_split_2 R V' V' q inF
    have h3HH := countTriples_split_3 H H V' q inF
    have h3HR := countTriples_split_3 H R V' q inF
    have h3RH := countTriples_split_3 R H V' q inF
    have h3RR := countTriples_split_3 R R V' q inF
    have eHRH : countTriples H R H inF = countTriples H H R inF := by
      rw [countTriples_swap23]; apply countTriples_congr; intro x y z; exact hG.sym23 x z y
    have eRHH : countTriples R H H inF = countTriples H H R inF := by
      rw [countTriples_swap12, countTriples_swap23]
      apply countTriples_congr; intro x y z; exact (hG.sym_cyc x y z).symm
    have eRHR : countTriples R H R inF = countTriples H R R inF := by
      rw [countTriples_swap12]; apply countTriples_congr; intro x y z; exact hG.sym12 y x z
    have eRRH : countTriples R R H inF = countTriples H R R inF := by
      rw [countTriples_swap23, countTriples_swap12]
      apply countTriples_congr; intro x y z; exact hG.sym_cyc y z x
    dsimp only [H, R, q] at h1 h2H h2R h3HH h3HR h3RH h3RR eHRH eRHH eRHR eRRH ⊢
    omega

/-! ## Section 4: Pure-Init Intersecting Graph Bound, Loomis-Whitney & Claim 8 (ZERO Füredi) -/

/-- Helper: Star graph centered at `c` has at most `2 * (|A| - 1)` ordered edges. -/
theorem countPairs_star_le (A : List Nat) (hnd : A.Nodup) (E : Nat → Nat → Bool)
    (hirr : ∀ x, E x x = false) (c : Nat) (hc : c ∈ A)
    (hstar : ∀ x ∈ A, ∀ y ∈ A, E x y = true → x = c ∨ y = c) :
    countPairs A A E ≤ 2 * (A.length - 1) := by
  have hsplit := sum_map_filter_partition (fun x => x == c)
    (fun x => (A.filter (fun y => E x y)).length) A
  have hc_part : ((A.filter (fun x => x == c)).map
      (fun x => (A.filter (fun y => E x y)).length)).sum ≤ A.length - 1 := by
    have h1 : ∀ x ∈ A.filter (fun x => x == c),
        (A.filter (fun y => E x y)).length ≤ A.length - 1 := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hle : (A.filter (fun y => E x y)).length ≤ (A.filter (fun y => y != x)).length := by
        apply filter_length_le_of_imp
        intro y _ hxy
        simp only [bne_iff_ne]
        intro h; subst h; rw [hirr] at hxy; cases hxy
      have heq := filter_ne_length_eq A x hnd hx'.1
      omega
    have hlen : (A.filter (fun x => x == c)).length ≤ 1 :=
      nodup_length_le_one_of_unique _ (hnd.filter _) (fun a ha b hb => by
        have ha' := beq_iff_eq.mp (List.mem_filter.mp ha).2
        have hb' := beq_iff_eq.mp (List.mem_filter.mp hb).2
        rw [ha', hb'])
    have hb := sum_map_le _ (fun _ => A.length - 1) (A.filter (fun x => x == c)) h1
    rw [sum_map_const] at hb
    have hm : (A.filter (fun x => x == c)).length * (A.length - 1) ≤ 1 * (A.length - 1) :=
      Nat.mul_le_mul_right (A.length - 1) hlen
    omega
  have hrest_part : ((A.filter (fun x => !(x == c))).map
      (fun x => (A.filter (fun y => E x y)).length)).sum ≤ A.length - 1 := by
    have h1 : ∀ x ∈ A.filter (fun x => !(x == c)),
        (A.filter (fun y => E x y)).length ≤ 1 := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hxc : x ≠ c := by
        have h := hx'.2
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
        exact h
      apply nodup_length_le_one_of_unique _ (hnd.filter _)
      intro a ha b hb
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      have hac : a = c := (hstar x hx'.1 a ha'.1 ha'.2).resolve_left hxc
      have hbc : b = c := (hstar x hx'.1 b hb'.1 hb'.2).resolve_left hxc
      rw [hac, hbc]
    have hb := sum_map_le _ (fun _ => 1) (A.filter (fun x => !(x == c))) h1
    rw [sum_map_const, Nat.mul_one] at hb
    have hcongr : (A.filter (fun x => !(x == c))).length = (A.filter (fun x => x != c)).length := rfl
    have heq := filter_ne_length_eq A c hnd hc
    omega
  unfold countPairs
  omega

/-- Pure-Init Erdős-Ko-Rado (r = 2) / Intersecting Graph Bound:
    Any simple intersecting graph on A has at most max(3, |A| - 1) edges (2*max(3, |A|-1) ordered). -/
theorem intersecting_graph_pairs_le (A : List Nat) (hnd : A.Nodup) (E : Nat → Nat → Bool)
    (hsym : ∀ x y, E x y = E y x) (hirr : ∀ x, E x x = false)
    (hinter : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      E a b = true → E c d = true → a = c ∨ a = d ∨ b = c ∨ b = d) :
    countPairs A A E ≤ 2 * max 3 (A.length - 1) := by
  by_cases hex1 : ∃ u ∈ A, ∃ v ∈ A, E u v = true
  · rcases hex1 with ⟨u, hu, v, hv, huv⟩
    have huv_ne : u ≠ v := by intro h; subst h; rw [hirr] at huv; cases huv
    by_cases hstar_u : ∀ x ∈ A, ∀ y ∈ A, E x y = true → x = u ∨ y = u
    · have h1 := countPairs_star_le A hnd E hirr u hu hstar_u
      omega
    · have hex2 : ∃ a ∈ A, ∃ b ∈ A, E a b = true ∧ a ≠ u ∧ b ≠ u :=
        Classical.byContradiction (fun hnone => hstar_u (fun x hx y hy hxy => by
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hyu : y = u
            · exact Or.inr hyu
            · exact False.elim (hnone ⟨x, hx, y, hy, hxy, hxu, hyu⟩)))
      rcases hex2 with ⟨a, ha, b, hb, hab, hau, hbu⟩
      have hab_ne : a ≠ b := by intro h; subst h; rw [hirr] at hab; cases hab
      have hinter_uv_ab := hinter u hu v hv a ha b hb huv hab
      have hex_w : ∃ w ∈ A, w ≠ u ∧ w ≠ v ∧ E v w = true := by
        rcases hinter_uv_ab with rfl | rfl | rfl | rfl
        · exact False.elim (hau rfl)
        · exact False.elim (hbu rfl)
        · exact ⟨b, hb, hbu, hab_ne.symm, hab⟩
        · exact ⟨a, ha, hau, hab_ne, by rw [hsym]; exact hab⟩
      rcases hex_w with ⟨w, hw, hwu, hwv, hvw⟩
      by_cases hstar_v : ∀ x ∈ A, ∀ y ∈ A, E x y = true → x = v ∨ y = v
      · have h1 := countPairs_star_le A hnd E hirr v hv hstar_v
        omega
      · have hex3 : ∃ p ∈ A, ∃ q ∈ A, E p q = true ∧ p ≠ v ∧ q ≠ v :=
          Classical.byContradiction (fun hnone => hstar_v (fun x hx y hy hxy => by
            by_cases hxv : x = v
            · exact Or.inl hxv
            · by_cases hyv : y = v
              · exact Or.inr hyv
              · exact False.elim (hnone ⟨x, hx, y, hy, hxy, hxv, hyv⟩)))
        rcases hex3 with ⟨p, hp, q, hq, hpq, hpv, hqv⟩
        have h_uw : E u w = true := by
          have h1 := hinter u hu v hv p hp q hq huv hpq
          have h2 := hinter v hv w hw p hp q hq hvw hpq
          rcases h1 with rfl | rfl | rfl | rfl
          · rcases h2 with rfl | rfl | rfl | rfl
            · exact False.elim (hpv rfl)
            · exact False.elim (hqv rfl)
            · exact False.elim (hwu rfl)
            · exact hpq
          · rcases h2 with rfl | rfl | rfl | rfl
            · exact False.elim (hpv rfl)
            · exact False.elim (hqv rfl)
            · rw [hsym]; exact hpq
            · exact False.elim (hwu rfl)
          · exact False.elim (hpv rfl)
          · exact False.elim (hqv rfl)
        let inTri := fun z : Nat => (z == u) || (z == v) || (z == w)
        have hall_in : ∀ x ∈ A, ∀ y ∈ A, E x y = true → inTri x = true ∧ inTri y = true := by
          intro x hx y hy hxy
          have h1 := hinter u hu v hv x hx y hy huv hxy
          have h2 := hinter v hv w hw x hx y hy hvw hxy
          have h3 := hinter u hu w hw x hx y hy h_uw hxy
          simp only [inTri, Bool.or_eq_true, beq_iff_eq]
          rcases h1 with rfl | rfl | rfl | rfl <;>
            rcases h2 with h2' | h2' | h2' | h2' <;>
            rcases h3 with h3' | h3' | h3' | h3'
          all_goals
            first
            | exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr h2'.symm)⟩
            | exact ⟨Or.inl (Or.inl rfl), Or.inr h2'.symm⟩
            | exact ⟨Or.inl (Or.inl rfl), Or.inr h3'.symm⟩
            | exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl h3'.symm)⟩
            | exact ⟨Or.inl (Or.inr rfl), Or.inr h3'.symm⟩
            | exact ⟨Or.inl (Or.inr h2'.symm), Or.inl (Or.inl rfl)⟩
            | exact ⟨Or.inr h2'.symm, Or.inl (Or.inl rfl)⟩
            | exact ⟨Or.inr h3'.symm, Or.inl (Or.inl rfl)⟩
            | exact ⟨Or.inl (Or.inl h3'.symm), Or.inl (Or.inr rfl)⟩
            | exact ⟨Or.inr h3'.symm, Or.inl (Or.inr rfl)⟩
            | exact False.elim (huv_ne h2')
            | exact False.elim (huv_ne h2'.symm)
            | exact False.elim (huv_ne h3')
            | exact False.elim (huv_ne h3'.symm)
            | exact False.elim (hwu h2')
            | exact False.elim (hwu h2'.symm)
            | exact False.elim (hwu h3')
            | exact False.elim (hwu h3'.symm)
            | exact False.elim (hwv h2')
            | exact False.elim (hwv h2'.symm)
            | exact False.elim (hwv h3')
            | exact False.elim (hwv h3'.symm)
            | (subst h2'; rw [hirr] at hxy; cases hxy)
            | (subst h3'; rw [hirr] at hxy; cases hxy)
        have htri_len : (A.filter inTri).length ≤ 3 := by
          have hu1 := filter_length_union_le (fun z => (z == u) || (z == v)) (fun z => z == w) A
          have hu2 := filter_length_union_le (fun z => z == u) (fun z => z == v) A
          have hlen_eq : ∀ t : Nat, (A.filter (fun z => z == t)).length ≤ 1 := fun t =>
            nodup_length_le_one_of_unique _ (hnd.filter _) (fun x hx y hy => by
              have hx' := beq_iff_eq.mp (List.mem_filter.mp hx).2
              have hy' := beq_iff_eq.mp (List.mem_filter.mp hy).2
              rw [hx', hy'])
          have hlu := hlen_eq u; have hlv := hlen_eq v; have hlw := hlen_eq w
          dsimp only [inTri]
          omega
        have hred1 := countPairs_split_left A A inTri E
        have hred2 := countPairs_split_right (A.filter inTri) A inTri E
        have hz1 : countPairs (A.filter (fun x => !inTri x)) A E = 0 := by
          unfold countPairs
          apply sum_map_zero
          intro x hx
          have hx' := List.mem_filter.mp hx
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy hxy
          have ht := (hall_in x hx'.1 y hy hxy).1
          rw [ht] at hx'; simp at hx'
        have hz2 : countPairs (A.filter inTri) (A.filter (fun y => !inTri y)) E = 0 := by
          unfold countPairs
          apply sum_map_zero
          intro x hx
          have hx' := List.mem_filter.mp hx
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy hxy
          have hy' := List.mem_filter.mp hy
          have ht := (hall_in x hx'.1 y hy'.1 hxy).2
          rw [ht] at hy'; simp at hy'
        have htri_le : countPairs (A.filter inTri) (A.filter inTri) E ≤
            (A.filter inTri).length * ((A.filter inTri).length - 1) :=
          countPairs_le_all_ne (A.filter inTri) E (hnd.filter _) hirr
        have h6 : (A.filter inTri).length * ((A.filter inTri).length - 1) ≤ 6 := by
          have h1 : (A.filter inTri).length - 1 ≤ 2 := by omega
          exact mul_le_mul_of_le htri_len h1
        omega
  · have hzero : countPairs A A E = 0 := by
      unfold countPairs
      apply sum_map_zero
      intro x hx
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy hxy; exact hex1 ⟨x, hx, y, hy, hxy⟩
    omega

/-- Pure-Init Loomis-Whitney Triangle Bound:
    For ANY simple graph E on A, sixT3^2 <= twoD2^3 (i.e. 9 * t3(E)^2 <= 2 * |E|^3). -/
theorem sixT3_sq_le_twoD2_cube (A : List Nat) (E : Nat → Nat → Bool) :
    let sixT3 := countTriples A A A (fun x y z => E x y && E y z && E x z)
    let twoD2 := countPairs A A E
    sixT3 * sixT3 ≤ twoD2 * (twoD2 * twoD2) := by
  intro sixT3 twoD2
  let deg := fun x : Nat => (A.filter (fun y => E x y)).length
  let c := fun x y : Nat => (A.filter (fun z => E x z && E y z)).length
  let L : List Nat := A.flatMap (fun x => (A.filter (fun y => E x y)).map (fun y => c x y))
  have hlen_L : L.length = twoD2 := by
    have hflat_len : ∀ (xs : List Nat),
        (xs.flatMap (fun x => (A.filter (fun y => E x y)).map (fun y => c x y))).length =
        (xs.map (fun x => (A.filter (fun y => E x y)).length)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
          List.map_cons, List.sum_cons, ih]
    exact hflat_len A
  have hsum_L : L.sum = sixT3 := by
    dsimp only [L, sixT3, countTriples, countPairs]
    have hinner : ∀ x : Nat,
        ((A.filter (fun y => E x y)).map (fun y => c x y)).sum =
        (A.map (fun y => (A.filter (fun z => E x y && E y z && E x z)).length)).sum := by
      intro x
      have hpart := sum_map_filter_partition (fun y => E x y)
        (fun y => (A.filter (fun z => E x y && E y z && E x z)).length) A
      have hzero : ((A.filter (fun y => !E x y)).map
          (fun y => (A.filter (fun z => E x y && E y z && E x z)).length)).sum = 0 := by
        apply sum_map_zero
        intro y hy
        have hyf : E x y = false := by
          have h := (List.mem_filter.mp hy).2; simpa using h
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro z _ h; rw [hyf] at h; simp at h
      rw [← hpart, hzero, Nat.add_zero]
      congr 1; apply List.map_congr_left
      intro y hy
      have hyt : E x y = true := (List.mem_filter.mp hy).2
      dsimp only [c]
      congr 1; apply List.filter_congr
      intro z _
      rw [hyt]; cases E y z <;> cases E x z <;> rfl
    have hflat : ∀ (xs : List Nat),
        (xs.flatMap (fun x => (A.filter (fun y => E x y)).map (fun y => c x y))).sum =
        (xs.map (fun x => ((A.filter (fun y => E x y)).map (fun y => c x y)).sum)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    rw [hflat A]
    congr 1; apply List.map_congr_left; intro x _; exact hinner x
  have hsq_L : (L.map (fun t => t * t)).sum ≤ twoD2 * twoD2 := by
    have hflat_sq : ∀ (xs : List Nat),
        ((xs.flatMap (fun x => (A.filter (fun y => E x y)).map (fun y => c x y))).map
          (fun t => t * t)).sum =
        (xs.map (fun x => ((A.filter (fun y => E x y)).map (fun y => c x y * c x y)).sum)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_map, ih]
        rfl
    dsimp only [L]
    rw [hflat_sq A]
    have hstep1 : (A.map (fun x => ((A.filter (fun y => E x y)).map (fun y => c x y * c x y)).sum)).sum ≤
        (A.map (fun x => (A.map (fun y => deg x * deg y)).sum)).sum := by
      apply sum_map_le
      intro x _
      have hsub : ((A.filter (fun y => E x y)).map (fun y => c x y * c x y)).sum ≤
          ((A.filter (fun y => E x y)).map (fun y => deg x * deg y)).sum := by
        apply sum_map_le
        intro y _
        have hc1 : c x y ≤ deg x :=
          filter_length_le_of_imp _ _ A (fun z _ h => (Bool.and_eq_true _ _).mp h |>.1)
        have hc2 : c x y ≤ deg y :=
          filter_length_le_of_imp _ _ A (fun z _ h => (Bool.and_eq_true _ _).mp h |>.2)
        exact mul_le_mul_of_le hc1 hc2
      have hpart := sum_map_filter_partition (fun y => E x y) (fun y => deg x * deg y) A
      omega
    have hstep2 : (A.map (fun x => (A.map (fun y => deg x * deg y)).sum)).sum = twoD2 * twoD2 := by
      have h1 : ∀ x, (A.map (fun y => deg x * deg y)).sum = deg x * twoD2 := by
        intro x
        rw [sum_map_mul_left]
        rfl
      have hcongr : A.map (fun x => (A.map (fun y => deg x * deg y)).sum) =
          A.map (fun x => twoD2 * deg x) := by
        apply List.map_congr_left; intro x _; rw [h1 x, Nat.mul_comm]
      rw [hcongr, sum_map_mul_left]
      rfl
    omega
  have hcs := list_sum_sq_le L
  rw [hlen_L, hsum_L] at hcs
  exact Nat.le_trans hcs (Nat.mul_le_mul_left twoD2 hsq_L)

/-- Claim 8 (Formal — ZERO Füredi):
    For any E643Free 3-graph, sixF3 <= 6 * (h * max 3 (h - 2)) + sixT3,
    where sixT3 counts ordered M[H]-triangles. -/
theorem claim8_f3_d2_split
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF) :
    let H := V'.filter (inH V' v0 inF)
    let sixF3 := countTriples H H H inF
    let sixT3 := countTriples H H H (fun x y z => isM v0 inF x y && isM v0 inF y z && isM v0 inF x z)
    sixF3 ≤ 6 * (H.length * max 3 (H.length - 2)) + sixT3 := by
  intro H sixF3 sixT3
  have hH_sub : ∀ w ∈ H, w ∈ V' := fun w hw => (List.mem_filter.mp hw).1
  have hL_bound : countTriples H H H (fun u x y => inF u x y && isL v0 inF x y) ≤
      H.length * (2 * max 3 (H.length - 2)) := by
    apply countTriples_le_const_pairs
    intro u hu
    let Hu := H.filter (fun z => z != u)
    let Eu : Nat → Nat → Bool := fun x y => inF u x y && isL v0 inF x y
    have hsplit1 := countPairs_split_left H H (fun z => z != u) Eu
    have hsplit2 := countPairs_split_right Hu H (fun z => z != u) Eu
    have hz1 : countPairs (H.filter (fun z => !(z != u))) H Eu = 0 := by
      unfold countPairs
      apply sum_map_zero
      intro x hx
      have hxu : x = u := by
        have h := (List.mem_filter.mp hx).2
        simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at h; exact h
      subst hxu
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y _ h; simp only [Eu, Bool.and_eq_true] at h
      rw [hG.irr12] at h; cases h.1
    have hz2 : countPairs Hu (H.filter (fun z => !(z != u))) Eu = 0 := by
      unfold countPairs
      apply sum_map_zero
      intro x _
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy h
      have hyu : y = u := by
        have h' := (List.mem_filter.mp hy).2
        simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at h'; exact h'
      subst hyu
      simp only [Eu, Bool.and_eq_true] at h
      have hne := hG.ne_of_true h.1
      exact hne.2.1 rfl
    have hsymEu : ∀ x y, Eu x y = Eu y x := by
      intro x y; dsimp only [Eu, isL]
      rw [hG.sym23 u x y, bne_comm_nat x y, hG.sym23 v0 x y]
    have hirrEu : ∀ x, Eu x x = false := by intro x; simp [Eu, isL]
    have hinterEu : ∀ a ∈ Hu, ∀ b ∈ Hu, ∀ c ∈ Hu, ∀ d ∈ Hu,
        Eu a b = true → Eu c d = true → a = c ∨ a = d ∨ b = c ∨ b = d := by
      intro a ha b hb c hc d hd hab hcd
      by_cases hac : a = c
      · exact Or.inl hac
      · by_cases had : a = d
        · exact Or.inr (Or.inl had)
        · by_cases hbc : b = c
          · exact Or.inr (Or.inr (Or.inl hbc))
          · by_cases hbd : b = d
            · exact Or.inr (Or.inr (Or.inr hbd))
            · exfalso
              simp only [Eu, isL, Bool.and_eq_true, bne_iff_ne] at hab hcd
              have ha' := List.mem_filter.mp ha
              have hb' := List.mem_filter.mp hb
              have hc' := List.mem_filter.mp hc
              have hd' := List.mem_filter.mp hd
              have hv0u : v0 ≠ u := fun h => hv0 (h ▸ hH_sub u hu)
              have hv0a : v0 ≠ a := fun h => hv0 (h ▸ hH_sub a ha'.1)
              have hv0b : v0 ≠ b := fun h => hv0 (h ▸ hH_sub b hb'.1)
              have hv0c : v0 ≠ c := fun h => hv0 (h ▸ hH_sub c hc'.1)
              have hv0d : v0 ≠ d := fun h => hv0 (h ▸ hH_sub d hd'.1)
              exact link_matching_exclusion inF hF v0 u a b c d
                hv0u hv0a hv0b hv0c hv0d
                (Ne.symm (bne_iff_ne.mp ha'.2)) (Ne.symm (bne_iff_ne.mp hb'.2))
                (Ne.symm (bne_iff_ne.mp hc'.2)) (Ne.symm (bne_iff_ne.mp hd'.2))
                hac had hbc hbd hab.1 hcd.1 hab.2.2 hcd.2.2
    have hEKR := intersecting_graph_pairs_le Hu ((hnd.filter _).filter _) Eu hsymEu hirrEu hinterEu
    have hlenHu : Hu.length + 1 = H.length := filter_ne_length_eq H u (hnd.filter _) hu
    have hmax : Hu.length - 1 = H.length - 2 := by omega
    rw [hmax] at hEKR
    dsimp only [Hu, Eu] at hsplit1 hsplit2 hz1 hz2 hEKR ⊢
    omega
  have hpart : sixF3 ≤ sixT3 +
      countTriples H H H (fun u x y => inF u x y && isL v0 inF x y) +
      countTriples H H H (fun u x y => inF u x y && isL v0 inF u x) +
      countTriples H H H (fun u x y => inF u x y && isL v0 inF u y) := by
    dsimp only [sixF3, sixT3, countTriples, countPairs]
    rw [← sum_map_add, ← sum_map_add, ← sum_map_add]
    apply sum_map_le; intro u _
    rw [← sum_map_add, ← sum_map_add, ← sum_map_add]
    apply sum_map_le; intro x _
    have hpt : (H.filter (fun y => inF u x y)).length ≤
        (H.filter (fun y => isM v0 inF u x && isM v0 inF x y && isM v0 inF u y)).length +
        (H.filter (fun y => inF u x y && isL v0 inF x y)).length +
        (H.filter (fun y => inF u x y && isL v0 inF u x)).length +
        (H.filter (fun y => inF u x y && isL v0 inF u y)).length := by
      have h1 : (H.filter (fun y => inF u x y)).length ≤
          (H.filter (fun y =>
            ((isM v0 inF u x && isM v0 inF x y && isM v0 inF u y) ||
              (inF u x y && isL v0 inF x y)) ||
            ((inF u x y && isL v0 inF u x) ||
              (inF u x y && isL v0 inF u y)))).length := by
        apply filter_length_le_of_imp
        intro y _ huxy
        have hne := hG.ne_of_true huxy
        simp only [Bool.or_eq_true, Bool.and_eq_true, isM, isL, bne_iff_ne, Bool.not_eq_true']
        cases inF v0 u x
        · cases inF v0 x y
          · cases inF v0 u y
            · left; left; exact ⟨⟨⟨hne.1, rfl⟩, ⟨hne.2.2, rfl⟩⟩, ⟨hne.2.1, rfl⟩⟩
            · right; right; exact ⟨huxy, ⟨hne.2.1, rfl⟩⟩
          · left; right; exact ⟨huxy, ⟨hne.2.2, rfl⟩⟩
        · right; left; exact ⟨huxy, ⟨hne.1, rfl⟩⟩
      have hu1 := filter_length_union_le
        (fun y => (isM v0 inF u x && isM v0 inF x y && isM v0 inF u y) || (inF u x y && isL v0 inF x y))
        (fun y => (inF u x y && isL v0 inF u x) || (inF u x y && isL v0 inF u y)) H
      have hu2 := filter_length_union_le
        (fun y => isM v0 inF u x && isM v0 inF x y && isM v0 inF u y)
        (fun y => inF u x y && isL v0 inF x y) H
      have hu3 := filter_length_union_le
        (fun y => inF u x y && isL v0 inF u x)
        (fun y => inF u x y && isL v0 inF u y) H
      omega
    exact hpt
  have heq1 : countTriples H H H (fun u x y => inF u x y && isL v0 inF u x) =
      countTriples H H H (fun u x y => inF u x y && isL v0 inF x y) := by
    rw [countTriples_swap23, countTriples_swap12]
    apply countTriples_congr; intro u x y
    rw [hG.sym_cyc x y u]
  have heq2 : countTriples H H H (fun u x y => inF u x y && isL v0 inF u y) =
      countTriples H H H (fun u x y => inF u x y && isL v0 inF x y) := by
    rw [countTriples_swap12]
    apply countTriples_congr; intro u x y
    rw [hG.sym12 x u y]
  have hmul : 3 * (H.length * (2 * max 3 (H.length - 2))) = 6 * (H.length * max 3 (H.length - 2)) := by
    rw [Nat.mul_left_comm H.length 2 (max 3 (H.length - 2)), ← Nat.mul_assoc]
  omega

/-- Pure-Init Füredi-Free Discharge Lemma:
    If h <= 12 OR M[H] is sparse (4 * twoD2^3 <= 81 * h^4, i.e. d2 <= 1.363 * h^(4/3)),
    then Füredi's bound 2 * sixF3 <= 21 * h * (h - 1) holds UNCONDITIONALLY from E643Free! -/
theorem furedi_from_sparse_MH
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hcond :
      let H := V'.filter (inH V' v0 inF)
      let twoD2 := countPairs H H (isM v0 inF)
      H.length ≤ 12 ∨ 4 * (twoD2 * (twoD2 * twoD2)) ≤ 81 * (H.length * H.length * (H.length * H.length))) :
    let H := V'.filter (inH V' v0 inF)
    2 * countTriples H H H inF ≤ 21 * (H.length * (H.length - 1)) := by
  intro H
  rcases hcond with hh12 | hsparse
  · have htriv : countTriples H H H inF ≤ H.length * ((H.length - 1) * (H.length - 2)) :=
      (claim6_f2_f3_bounds V' v0 inF hnd hv0 hG hF).2
    have hh12' : H.length ≤ 12 := hh12
    have hmul : 2 * (H.length * ((H.length - 1) * (H.length - 2))) ≤ 21 * (H.length * (H.length - 1)) := by
      have h1 : 2 * (H.length - 2) ≤ 21 := by omega
      have h2 := Nat.mul_le_mul_left (H.length * (H.length - 1)) h1
      have l1 : H.length * (H.length - 1) * (2 * (H.length - 2)) =
          2 * (H.length * ((H.length - 1) * (H.length - 2))) := by
        rw [Nat.mul_left_comm (H.length * (H.length - 1)) 2 (H.length - 2), Nat.mul_assoc]
      have r1 : H.length * (H.length - 1) * 21 = 21 * (H.length * (H.length - 1)) :=
        Nat.mul_comm _ 21
      rw [l1, r1] at h2; exact h2
    omega
  · by_cases hh4 : H.length ≤ 4
    · have htriv : countTriples H H H inF ≤ H.length * ((H.length - 1) * (H.length - 2)) :=
        (claim6_f2_f3_bounds V' v0 inF hnd hv0 hG hF).2
      have hmul : 2 * (H.length * ((H.length - 1) * (H.length - 2))) ≤ 21 * (H.length * (H.length - 1)) := by
        have h1 : 2 * (H.length - 2) ≤ 21 := by omega
        have h2 := Nat.mul_le_mul_left (H.length * (H.length - 1)) h1
        have l1 : H.length * (H.length - 1) * (2 * (H.length - 2)) =
            2 * (H.length * ((H.length - 1) * (H.length - 2))) := by
          rw [Nat.mul_left_comm (H.length * (H.length - 1)) 2 (H.length - 2), Nat.mul_assoc]
        have r1 : H.length * (H.length - 1) * 21 = 21 * (H.length * (H.length - 1)) :=
          Nat.mul_comm _ 21
        rw [l1, r1] at h2; exact h2
      omega
    · have hh5 : 5 ≤ H.length := by omega
      let sixT3 := countTriples H H H (fun x y z => isM v0 inF x y && isM v0 inF y z && isM v0 inF x z)
      have hc8 : countTriples H H H inF ≤ 6 * (H.length * max 3 (H.length - 2)) + sixT3 :=
        claim8_f3_d2_split V' v0 inF hnd hv0 hG hF
      have hlw : sixT3 * sixT3 ≤ countPairs H H (isM v0 inF) *
          (countPairs H H (isM v0 inF) * countPairs H H (isM v0 inF)) :=
        sixT3_sq_le_twoD2_cube H (isM v0 inF)
      have hsparse' : 4 * (countPairs H H (isM v0 inF) *
          (countPairs H H (isM v0 inF) * countPairs H H (isM v0 inF))) ≤
          81 * (H.length * H.length * (H.length * H.length)) := hsparse
      have hsq : (2 * sixT3) * (2 * sixT3) ≤ (9 * (H.length * H.length)) * (9 * (H.length * H.length)) := by
        have l1 : (2 * sixT3) * (2 * sixT3) = 4 * (sixT3 * sixT3) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm sixT3 2 sixT3, ← Nat.mul_assoc]
        have r1 : (9 * (H.length * H.length)) * (9 * (H.length * H.length)) =
            81 * (H.length * H.length * (H.length * H.length)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (H.length * H.length) 9 (H.length * H.length), ← Nat.mul_assoc]
        rw [l1, r1]
        exact Nat.le_trans (Nat.mul_le_mul_left 4 hlw) hsparse'
      have h2T3 : 2 * sixT3 ≤ 9 * (H.length * H.length) :=
        Classical.byContradiction (fun hgt => by
          have hlt : 9 * (H.length * H.length) + 1 ≤ 2 * sixT3 := by omega
          have hm := mul_le_mul_of_le hlt hlt
          have hgt2 : (9 * (H.length * H.length)) * (9 * (H.length * H.length)) <
              (9 * (H.length * H.length) + 1) * (9 * (H.length * H.length) + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          omega)
      have hmax : max 3 (H.length - 2) = H.length - 2 := by omega
      rw [hmax] at hc8
      have he1 : H.length * (H.length - 2) + 2 * H.length = H.length * H.length := by
        have : H.length * (H.length - 2) + H.length * 2 = H.length * H.length := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [Nat.mul_comm H.length 2] at this; exact this
      have he2 : H.length * (H.length - 1) + H.length = H.length * H.length := by
        have : H.length * (H.length - 1) + H.length * 1 = H.length * H.length := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      omega

/-! ## Section 5: Arithmetic Cores (Teorem 31A, 31B, and n <= 103 Discharge) -/

theorem quad_le_on_interval {A B C lo hi n : Nat}
    (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : A * (lo * lo) + C ≤ B * lo)
    (h2 : A * (hi * hi) + C ≤ B * hi) :
    A * (n * n) + C ≤ B * n := by
  by_cases hdeg : lo = hi
  · subst hdeg
    have hnl : n = lo := by omega
    subst hnl; exact h1
  · have hpos : 0 < hi - lo := by omega
    have hmul : (hi - lo) * (A * (n * n) + C) ≤ (hi - lo) * (B * n) := by
      have hkey : (hi - lo) * (n * n) ≤ (hi - n) * (lo * lo) + (n - lo) * (hi * hi) := by
        have eq1 : (hi - n) * (lo * lo) + (n - lo) * (hi * hi) =
            (hi - lo) * (n * n) + (hi - lo) * ((n - lo) * (hi - n)) := by
          have e1 : (hi - n) * (lo * lo) + n * (lo * lo) = hi * (lo * lo) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e2 : (n - lo) * (hi * hi) + lo * (hi * hi) = n * (hi * hi) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e4 : n * hi + lo * n = n * n + lo * hi + (n - lo) * (hi - n) := by
            have f1 : (n - lo) * (hi - n) + (n - lo) * n = (n - lo) * hi := by
              rw [← Nat.mul_add]; congr 1; omega
            have f2 : (n - lo) * n + lo * n = n * n := by
              rw [← Nat.add_mul]; congr 1; omega
            have f3 : (n - lo) * hi + lo * hi = n * hi := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have e5 : (hi - lo) * (n * hi + lo * n) =
              (hi - lo) * (n * n) + (hi - lo) * (lo * hi) + (hi - lo) * ((n - lo) * (hi - n)) := by
            rw [e4, Nat.mul_add, Nat.mul_add]
          have e6 : (hi - lo) * (n * hi + lo * n) + lo * (n * hi + lo * n) =
              hi * (n * hi + lo * n) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e7 : (hi - lo) * (lo * hi) + lo * (lo * hi) = hi * (lo * hi) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e8 : hi * (n * hi) = n * (hi * hi) := Nat.mul_left_comm hi n hi
          have e9 : hi * (lo * n) = lo * (n * hi) := by
            rw [Nat.mul_left_comm hi lo n, Nat.mul_comm hi n]
          have e10 : lo * (lo * n) = n * (lo * lo) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (lo * lo) n]
          have e11 : hi * (lo * hi) = lo * (hi * hi) := Nat.mul_left_comm hi lo hi
          have e12 : lo * (lo * hi) = hi * (lo * lo) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (lo * lo) hi]
          rw [Nat.mul_add lo, Nat.mul_add hi] at e6
          rw [e8, e9, e10] at e6
          omega
        omega
      have hA : (hi - lo) * (A * (n * n)) ≤
          (hi - n) * (A * (lo * lo)) + (n - lo) * (A * (hi * hi)) := by
        have l1 : (hi - lo) * (A * (n * n)) = A * ((hi - lo) * (n * n)) :=
          Nat.mul_left_comm (hi - lo) A (n * n)
        have r1 : (hi - n) * (A * (lo * lo)) + (n - lo) * (A * (hi * hi)) =
            A * ((hi - n) * (lo * lo) + (n - lo) * (hi * hi)) := by
          rw [Nat.mul_add, Nat.mul_left_comm (hi - n) A (lo * lo), Nat.mul_left_comm (n - lo) A (hi * hi)]
        rw [l1, r1]
        exact Nat.mul_le_mul_left A hkey
      have hC : (hi - lo) * C = (hi - n) * C + (n - lo) * C := by
        rw [← Nat.add_mul]; congr 1; omega
      have hB : (hi - n) * (B * lo) + (n - lo) * (B * hi) = (hi - lo) * (B * n) := by
        rw [Nat.mul_left_comm (hi - n) B lo, Nat.mul_left_comm (n - lo) B hi,
            Nat.mul_left_comm (hi - lo) B n, ← Nat.mul_add]
        congr 1
        have f1 : (hi - n) * lo + n * lo = hi * lo := by rw [← Nat.add_mul]; congr 1; omega
        have f2 : (n - lo) * hi + lo * hi = n * hi := by rw [← Nat.add_mul]; congr 1; omega
        have f3 : (hi - lo) * n + lo * n = hi * n := by rw [← Nat.add_mul]; congr 1; omega
        have c1 : hi * lo = lo * hi := Nat.mul_comm hi lo
        have c2 : n * lo = lo * n := Nat.mul_comm n lo
        have c3 : n * hi = hi * n := Nat.mul_comm n hi
        omega
      have hcomb1 := Nat.mul_le_mul_left (hi - n) h1
      have hcomb2 := Nat.mul_le_mul_left (n - lo) h2
      rw [Nat.mul_add] at hcomb1 hcomb2 ⊢
      omega
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- For ALL 13 <= n <= 103 and 19 * d <= n^2, Claim 3 forces h <= 12 (tight: first h >= 13 at n = 104). -/
theorem n_le_103_forces_h_le_12
    (n d d0 h : Nat)
    (hn_lo : 13 ≤ n) (hn_hi : n ≤ 103)
    (hd_hi : 19 * d ≤ n * n) (hd0_le : d0 ≤ d)
    (h_deg_coarse : h * (n - 5) ≤ 4 * (d - d0))
    (h_deg_sharp : h * (n - 5) ≤ 2 * (d - d0) + h * (h - 1)) :
    h ≤ 12 := by
  by_cases hh12 : h ≤ 12
  · exact hh12
  · exfalso
    have hh13 : 13 ≤ h := by omega
    have hcoarse : 19 * (h * (n - 5)) ≤ 4 * (n * n) := by
      calc 19 * (h * (n - 5))
          ≤ 19 * (4 * (d - d0)) := Nat.mul_le_mul_left 19 h_deg_coarse
        _ ≤ 19 * (4 * d) := Nat.mul_le_mul_left 19 (by omega)
        _ = 4 * (19 * d) := Nat.mul_left_comm 19 4 d
        _ ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 hd_hi
    by_cases hn56 : n ≤ 56
    · have hq := quad_le_on_interval (A := 4) (B := 247) (C := 1236) (lo := 13) (hi := 56)
        hn_lo hn56 (by omega) (by omega)
      have h1 : 247 * (n - 5) ≤ 19 * (h * (n - 5)) := by
        have e : 13 * (n - 5) ≤ h * (n - 5) := Nat.mul_le_mul_right (n - 5) hh13
        have e2 := Nat.mul_le_mul_left 19 e
        rw [← Nat.mul_assoc] at e2; exact e2
      omega
    · have hn57 : 57 ≤ n := by omega
      by_cases hh23 : 23 ≤ h
      · have hq := quad_le_on_interval (A := 4) (B := 437) (C := 2186) (lo := 57) (hi := 103)
          hn57 hn_hi (by omega) (by omega)
        have h1 : 437 * (n - 5) ≤ 19 * (h * (n - 5)) := by
          have e : 23 * (n - 5) ≤ h * (n - 5) := Nat.mul_le_mul_right (n - 5) hh23
          have e2 := Nat.mul_le_mul_left 19 e
          rw [← Nat.mul_assoc] at e2; exact e2
        omega
      · have hh22 : h ≤ 22 := by omega
        have h_sharp_sub : h * (n - 4 - h) ≤ 2 * (d - d0) := by
          have h1 : h * (n - 4 - h) + h * (h - 1) = h * (n - 5) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hsharp : 19 * (h * (n - 4 - h)) ≤ 2 * (n * n) := by
          calc 19 * (h * (n - 4 - h))
              ≤ 19 * (2 * (d - d0)) := Nat.mul_le_mul_left 19 h_sharp_sub
            _ ≤ 19 * (2 * d) := Nat.mul_le_mul_left 19 (by omega)
            _ = 2 * (19 * d) := Nat.mul_left_comm 19 2 d
            _ ≤ 2 * (n * n) := Nat.mul_le_mul_left 2 hd_hi
        have hmin13 : 13 * (n - 17) ≤ h * (n - 4 - h) := by
          have e1 : (h - 13) * (n - 17 - h) + (h - 13) * h = (h - 13) * (n - 17) := by
            rw [← Nat.mul_add]; congr 1; omega
          have e2 : (h - 13) * (n - 17) + 13 * (n - 17) = h * (n - 17) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e3 : h * (n - 4 - h) + h * (h - 13) = h * (n - 17) := by
            rw [← Nat.mul_add]; congr 1; omega
          have e4 : (h - 13) * h = h * (h - 13) := Nat.mul_comm (h - 13) h
          omega
        have hq := quad_le_on_interval (A := 2) (B := 247) (C := 4200) (lo := 57) (hi := 103)
          hn57 hn_hi (by omega) (by omega)
        have h1 : 247 * (n - 17) ≤ 19 * (h * (n - 4 - h)) := by
          have e := Nat.mul_le_mul_left 19 hmin13
          rw [← Nat.mul_assoc] at e; exact e
        omega

/-- Teorem 31A Arithmetic Core:
    For ALL n >= 13, ALL d >= 2 (NO upper bound on d!), h <= 2, ZERO Füredi assumption. -/
theorem theorem31A_arithmetic_core
    (n d d0 h twoF1 twoF2 sixF3 : Nat)
    (hn : 13 ≤ n) (hd_lo : 2 ≤ d) (hd0_le : d0 ≤ d) (hh2 : h ≤ 2)
    (h_deg_sharp : h * (n - 5) ≤ 2 * (d - d0) + h * (h - 1))
    (h_f1_A : twoF1 ≤ h * (n - 1 - h))
    (h_f1_B : twoF1 ≤ 2 * h + 2 * d0 + h * (h - 1))
    (h_f2 : twoF2 ≤ h * (h - 1))
    (h_f3_triv : sixF3 ≤ h * ((h - 1) * (h - 2))) :
    2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 ≤ 6 * d + 2 * h := by
  have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [Nat.zero_mul] at h_f1_A h_f2 h_f3_triv
    omega
  · simp only [Nat.one_mul, Nat.sub_self, Nat.mul_zero] at h_deg_sharp h_f1_A h_f1_B h_f2 h_f3_triv
    omega
  · simp only [Nat.sub_self, Nat.mul_zero] at h_f3_triv
    omega

/-- Teorem 31B Arithmetic Core:
    For ALL n >= 13, ALL d >= 2 (NO upper bound on d!), and 35 * h <= 4 * n (under Füredi). -/
theorem theorem31B_arithmetic_core
    (n d d0 h twoF1 twoF2 sixF3 : Nat)
    (hn : 13 ≤ n) (hd_lo : 2 ≤ d) (hd0_le : d0 ≤ d)
    (hh_bound : 35 * h ≤ 4 * n)
    (h_deg_sharp : h * (n - 5) ≤ 2 * (d - d0) + h * (h - 1))
    (h_f1_A : twoF1 ≤ h * (n - 1 - h))
    (h_f1_B : twoF1 ≤ 2 * h + 2 * d0 + h * (h - 1))
    (h_f2 : twoF2 ≤ h * (h - 1))
    (h_f3_triv : sixF3 ≤ h * ((h - 1) * (h - 2)))
    (h_f3_furedi : 2 * sixF3 ≤ 21 * (h * (h - 1))) :
    2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 ≤ 6 * d + 2 * h := by
  by_cases hh2 : h ≤ 2
  · exact theorem31A_arithmetic_core n d d0 h twoF1 twoF2 sixF3
      hn hd_lo hd0_le hh2 h_deg_sharp h_f1_A h_f1_B h_f2 h_f3_triv
  · have hh3 : 3 ≤ h := by omega
    let t := d - d0
    have ht_def : d0 + t = d := Nat.add_sub_of_le hd0_le
    have h_f1_sharp : twoF1 ≤ 2 * t + 3 * h := by
      have h_id : h * (n - 1 - h) + h * (h - 1) ≤ h * (n - 5) + 3 * h := by
        have e1 : h * (n - 1 - h) + h * h = h * (n - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have e2 : h * (n - 5) + h * 4 = h * (n - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have e3 : h * (h - 1) + h * 1 = h * h := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      omega
    by_cases hA : 14 * h + 27 * (h * (h - 1)) + 10 ≤ 8 * d0
    · omega
    · have h_sharp_sub : h * (n - 4 - h) ≤ 2 * t := by
        have h1 : h * (n - 4 - h) + h * (h - 1) = h * (n - 5) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have h_h2 : h * (h - 1) + h = h * h := by
        have : h * (h - 1) + h * 1 = h * h := by rw [← Nat.mul_add]; congr 1; omega
        omega
      have h_105 : 105 * (h * h) ≤ 12 * (h * n) := by
        have h1 := Nat.mul_le_mul_left (3 * h) hh_bound
        have l1 : 3 * h * (35 * h) = 105 * (h * h) := by
          rw [Nat.mul_assoc 3 h (35 * h), Nat.mul_left_comm h 35 h, ← Nat.mul_assoc]
        have r1 : 3 * h * (4 * n) = 12 * (h * n) := by
          rw [Nat.mul_assoc 3 h (4 * n), Nat.mul_left_comm h 4 n, ← Nat.mul_assoc]
        rw [l1, r1] at h1; exact h1
      have h_split_t : 12 * (h * (n - 4 - h)) + 48 * h + 12 * (h * h) = 12 * (h * n) := by
        have e1 : h * (n - 4 - h) + h * (4 + h) = h * n := by
          rw [← Nat.mul_add]; congr 1; omega
        have e2 : h * (4 + h) = 4 * h + h * h := by
          rw [Nat.mul_add, Nat.mul_comm h 4]
        omega
      have h_24t : 12 * (h * (n - 4 - h)) ≤ 24 * t := by
        have e := Nat.mul_le_mul_left 12 h_sharp_sub
        rw [← Nat.mul_assoc 12 2 t] at e; exact e
      omega

/-! ## Section 6: Master End-to-End Theorems (Teorem 31A, 31B, 31C, 31D) -/

/-- Helper bridging the arithmetic core inequality directly to |F| < S(n). -/
theorem edge_strict_lt_of_core
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hcore :
      let H := V'.filter (inH V' v0 inF)
      let R := V'.filter (fun w => !inH V' v0 inF w)
      let d := countPairs V' V' (isM v0 inF) / 2
      let d0 := countPairs R R (isM v0 inF) / 2
      2 * d0 + 3 * countTriples H R R inF + 3 * countTriples H H R inF +
        countTriples H H H inF + 5 ≤ 6 * d + 2 * H.length) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 := by
  let H := V'.filter (inH V' v0 inF)
  let R := V'.filter (fun w => !inH V' v0 inF w)
  let twoD := countPairs V' V' (isM v0 inF)
  let twoD0 := countPairs R R (isM v0 inF)
  let d := twoD / 2
  let d0 := twoD0 / 2
  have hsymM : ∀ x y, isM v0 inF x y = isM v0 inF y x := by
    intro x y; unfold isM; rw [bne_comm_nat x y, hG.sym23 v0 x y]
  have hirrM : ∀ x, isM v0 inF x x = false := by intro x; simp [isM]
  have hevD : twoD % 2 = 0 := countPairs_even_of_sym_irr V' (isM v0 inF) hsymM hirrM
  have hevD0 : twoD0 % 2 = 0 := countPairs_even_of_sym_irr R (isM v0 inF) hsymM hirrM
  have h2d : 2 * d = twoD := by omega
  have h2d0 : 2 * d0 = twoD0 := by omega
  have hc4 := claim4_f0_bound V' v0 inF hnd hv0 hG hF
  have hc7 := claim7_edge_partition V' v0 inF hnd hG
  have hHR_len : H.length + R.length = V'.length :=
    filter_length_partition (inH V' v0 inF) V'
  have hevenV : (V'.length * (V'.length - 1)) % 2 = 0 := by
    have h1 : V'.length % 2 = 0 ∨ V'.length % 2 = 1 := by omega
    rcases h1 with he | ho
    · have : ∃ k, V'.length = 2 * k := ⟨V'.length / 2, by omega⟩
      rcases this with ⟨k, hk⟩
      rw [hk, Nat.mul_assoc]; omega
    · have : ∃ k, V'.length - 1 = 2 * k := ⟨(V'.length - 1) / 2, by omega⟩
      rcases this with ⟨k, hk⟩
      rw [hk, Nat.mul_comm V'.length (2 * k), Nat.mul_assoc]; omega
  have h6lt :
      6 * (countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6) <
      6 * (V'.length * (V'.length - 1) / 2 + V'.length / 3) := by
    have hA : 6 * (countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6) ≤
        3 * countPairs V' V' (isL v0 inF) + countTriples V' V' V' inF := by omega
    have hB : 3 * (V'.length * (V'.length - 1)) + 2 * V'.length - 4 ≤
        6 * (V'.length * (V'.length - 1) / 2 + V'.length / 3) := by omega
    have hL_eq : countPairs V' V' (isL v0 inF) + 2 * d = V'.length * (V'.length - 1) := by
      have := hc7.1
      dsimp only [twoD, d] at h2d ⊢
      omega
    have hF_eq : countTriples V' V' V' inF =
        countTriples R R R inF + 3 * countTriples H R R inF +
        3 * countTriples H H R inF + countTriples H H H inF := hc7.2
    have hF0 : countTriples R R R inF ≤ 2 * R.length + 2 * d0 := by
      dsimp only [twoD0, d0, R] at h2d0 hc4 ⊢
      omega
    dsimp only [H, R, twoD, twoD0, d, d0] at hcore hF_eq hL_eq hF0 hHR_len ⊢
    omega
  omega

/-- Teorem 31A (Unconditional h <= 2 Star-Stability):
    For ALL n >= 13, ALL d >= 2 (NO upper bound on d!), and h <= 2,
    |F| < S(n) holds UNCONDITIONALLY (ZERO Füredi assumption). -/
theorem theorem31A_end_to_end_unconditional_h_le_2
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hh2 : (V'.filter (inH V' v0 inF)).length ≤ 2) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 := by
  apply edge_strict_lt_of_core V' v0 inF hnd hv0 hG hF
  let n := V'.length + 1
  let H := V'.filter (inH V' v0 inF)
  let R := V'.filter (fun w => !inH V' v0 inF w)
  let twoD := countPairs V' V' (isM v0 inF)
  let twoD0 := countPairs R R (isM v0 inF)
  let d := twoD / 2
  let d0 := twoD0 / 2
  have hsymM : ∀ x y, isM v0 inF x y = isM v0 inF y x := by
    intro x y; unfold isM; rw [bne_comm_nat x y, hG.sym23 v0 x y]
  have hirrM : ∀ x, isM v0 inF x x = false := by intro x; simp [isM]
  have hevD : twoD % 2 = 0 := countPairs_even_of_sym_irr V' (isM v0 inF) hsymM hirrM
  have hevD0 : twoD0 % 2 = 0 := countPairs_even_of_sym_irr R (isM v0 inF) hsymM hirrM
  have h2d : 2 * d = twoD := by omega
  have h2d0 : 2 * d0 = twoD0 := by omega
  have hc3 := claim3_heavy_degree_split V' v0 inF hnd hG
  have hc5A := claim5A_f1_bound V' v0 inF hnd hv0 hG hF
  have hc5B := claim5B_f1_bound V' v0 inF hnd hv0 hG hF
  have hc6 := claim6_f2_f3_bounds V' v0 inF hnd hv0 hG hF
  have hHR_len : H.length + R.length = V'.length :=
    filter_length_partition (inH V' v0 inF) V'
  have hR_eq : R.length = n - 1 - H.length := by dsimp [n]; omega
  have hn5 : n - 5 = V'.length - 4 := by dsimp [n]; omega
  exact theorem31A_arithmetic_core n d d0 H.length
    (countTriples H R R inF) (countTriples H H R inF) (countTriples H H H inF)
    hn hd_lo
    (by have h1 := hc3.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    hh2
    (by rw [hn5]; have h1 := hc3.2.2; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [← hR_eq]; exact hc5A)
    (by dsimp only [twoD0] at h2d0; rw [h2d0]; exact hc5B)
    hc6.1 hc6.2

/-- Teorem 31B (Global Heavy-Vertex Star-Stability):
    For ALL n >= 13, ALL d >= 2 (NO upper bound on d!), and 35 * h <= 4 * n (under Füredi),
    |F| < S(n). -/
theorem theorem31B_end_to_end_global_heavy_count
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hh_bound : 35 * (V'.filter (inH V' v0 inF)).length ≤ 4 * (V'.length + 1))
    (h_furedi :
      let H := V'.filter (inH V' v0 inF)
      2 * countTriples H H H inF ≤ 21 * (H.length * (H.length - 1))) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 := by
  apply edge_strict_lt_of_core V' v0 inF hnd hv0 hG hF
  let n := V'.length + 1
  let H := V'.filter (inH V' v0 inF)
  let R := V'.filter (fun w => !inH V' v0 inF w)
  let twoD := countPairs V' V' (isM v0 inF)
  let twoD0 := countPairs R R (isM v0 inF)
  let d := twoD / 2
  let d0 := twoD0 / 2
  have hsymM : ∀ x y, isM v0 inF x y = isM v0 inF y x := by
    intro x y; unfold isM; rw [bne_comm_nat x y, hG.sym23 v0 x y]
  have hirrM : ∀ x, isM v0 inF x x = false := by intro x; simp [isM]
  have hevD : twoD % 2 = 0 := countPairs_even_of_sym_irr V' (isM v0 inF) hsymM hirrM
  have hevD0 : twoD0 % 2 = 0 := countPairs_even_of_sym_irr R (isM v0 inF) hsymM hirrM
  have h2d : 2 * d = twoD := by omega
  have h2d0 : 2 * d0 = twoD0 := by omega
  have hc3 := claim3_heavy_degree_split V' v0 inF hnd hG
  have hc5A := claim5A_f1_bound V' v0 inF hnd hv0 hG hF
  have hc5B := claim5B_f1_bound V' v0 inF hnd hv0 hG hF
  have hc6 := claim6_f2_f3_bounds V' v0 inF hnd hv0 hG hF
  have hHR_len : H.length + R.length = V'.length :=
    filter_length_partition (inH V' v0 inF) V'
  have hR_eq : R.length = n - 1 - H.length := by dsimp [n]; omega
  have hn5 : n - 5 = V'.length - 4 := by dsimp [n]; omega
  exact theorem31B_arithmetic_core n d d0 H.length
    (countTriples H R R inF) (countTriples H H R inF) (countTriples H H H inF)
    hn hd_lo
    (by have h1 := hc3.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    hh_bound
    (by rw [hn5]; have h1 := hc3.2.2; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [← hR_eq]; exact hc5A)
    (by dsimp only [twoD0] at h2d0; rw [h2d0]; exact hc5B)
    hc6.1 hc6.2 h_furedi

/-- Teorem 31C (Füredi-Free End-to-End Global Heavy-Vertex Star-Stability):
    For ALL n >= 13, ALL d >= 2 (NO upper bound on d!), 35 * h <= 4 * n,
    AND (h <= 12 ∨ 4 * twoD2^3 <= 81 * h^4), |F| < S(n) holds with ZERO Füredi assumption! -/
theorem theorem31C_end_to_end_furedi_free_global_heavy
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hh_bound : 35 * (V'.filter (inH V' v0 inF)).length ≤ 4 * (V'.length + 1))
    (hcond :
      let H := V'.filter (inH V' v0 inF)
      let twoD2 := countPairs H H (isM v0 inF)
      H.length ≤ 12 ∨ 4 * (twoD2 * (twoD2 * twoD2)) ≤ 81 * (H.length * H.length * (H.length * H.length))) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 :=
  theorem31B_end_to_end_global_heavy_count V' v0 inF hnd hv0 hG hF hn hd_lo hh_bound
    (furedi_from_sparse_MH V' v0 inF hnd hv0 hG hF hcond)

/-- Teorem 31D (Exact Füredi Discharge for ALL 13 <= n <= 103 in Teorem 30):
    For ALL 13 <= n <= 103 and 19 * d <= n^2, Füredi's hypothesis in Teorem 30
    (`2 * countTriples H H H inF <= 21 * (H.length * (H.length - 1))`) holds UNCONDITIONALLY
    from E643Free alone (ZERO d2 condition, ZERO Füredi assumption). -/
theorem theorem31D_furedi_discharge_n_le_103
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn_lo : 13 ≤ V'.length + 1)
    (hn_hi : V'.length + 1 ≤ 103)
    (hd_hi : 19 * (countPairs V' V' (isM v0 inF) / 2) ≤ (V'.length + 1) * (V'.length + 1)) :
    let H := V'.filter (inH V' v0 inF)
    2 * countTriples H H H inF ≤ 21 * (H.length * (H.length - 1)) := by
  let n := V'.length + 1
  let H := V'.filter (inH V' v0 inF)
  let R := V'.filter (fun w => !inH V' v0 inF w)
  let twoD := countPairs V' V' (isM v0 inF)
  let twoD0 := countPairs R R (isM v0 inF)
  let d := twoD / 2
  let d0 := twoD0 / 2
  have hsymM : ∀ x y, isM v0 inF x y = isM v0 inF y x := by
    intro x y; unfold isM; rw [bne_comm_nat x y, hG.sym23 v0 x y]
  have hirrM : ∀ x, isM v0 inF x x = false := by intro x; simp [isM]
  have hevD : twoD % 2 = 0 := countPairs_even_of_sym_irr V' (isM v0 inF) hsymM hirrM
  have hevD0 : twoD0 % 2 = 0 := countPairs_even_of_sym_irr R (isM v0 inF) hsymM hirrM
  have h2d : 2 * d = twoD := by omega
  have h2d0 : 2 * d0 = twoD0 := by omega
  have hc3 := claim3_heavy_degree_split V' v0 inF hnd hG
  have hn5 : n - 5 = V'.length - 4 := by dsimp [n]; omega
  have hh12 : H.length ≤ 12 := n_le_103_forces_h_le_12 n d d0 H.length hn_lo hn_hi hd_hi
    (by have h1 := hc3.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [hn5]; have h1 := hc3.2.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [hn5]; have h1 := hc3.2.2; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
  exact furedi_from_sparse_MH V' v0 inF hnd hv0 hG hF (Or.inl hh12)

#print axioms intersecting_graph_pairs_le
#print axioms sixT3_sq_le_twoD2_cube
#print axioms claim8_f3_d2_split
#print axioms furedi_from_sparse_MH
#print axioms n_le_103_forces_h_le_12
#print axioms theorem31A_end_to_end_unconditional_h_le_2
#print axioms theorem31B_end_to_end_global_heavy_count
#print axioms theorem31C_end_to_end_furedi_free_global_heavy
#print axioms theorem31D_furedi_discharge_n_le_103

end AlpLab.E643.Teorem31
