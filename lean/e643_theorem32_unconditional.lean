/-
  Erdős Problem #643 (t = 3) — Unconditional Quadratic Star-Stability & Global Heavy-Vertex Bounds
  Pure-Init Lean 4.37.1 Single-File Assembly (Version 2.0.0):
    - ZERO external imports (pure Lean 4 Init, no Mathlib)
    - ZERO sorry, ZERO admit, ZERO decide, ZERO native_decide, ZERO custom axioms, ZERO warnings
    - Namespaces and main machine-checked theorems:
        * AlpLab.E643.Teorem31:
            Claims 1-8, Loomis-Whitney (sixT3_sq_le_twoD2_cube), Theorem 30,
            and Theorems 31A-31F (including two-stage n <= 103 Füredi discharge).
        * AlpLab.E643.Furedi1984:
            Full pure-Init Lean 4 formalization of Füredi (1984) r = 3
            (theorem32_furedi_1984_bound: 2 * countTriples H H H inF <= 21 * h * (h - 1))
            via bipartite C4-free subgraphs, Füredi Lemma 4.4-4.5, 3-partite bound,
            and exact 3^h 3-coloring averaging (zero factorials).
        * AlpLab.E643.Teorem32:
            (A) theorem32A_unconditional_quadratic_star_stability_all_n:
                ALL n >= 13, 2 <= d <= floor(n^2/19) -> |F| < S(n) (ZERO h_furedi)
            (B) theorem32B_unconditional_global_heavy_count_all_n:
                ALL n >= 13, ALL d >= 2, 35*h <= 4*n -> |F| < S(n) (ZERO h_furedi)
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

/-- Core Universal Quadratic Star-Stability Arithmetic Theorem (Teorem 30):
    For ALL n >= 13 and 2 <= d <= floor(n^2 / 19), any parameters (d0, h, twoF1, twoF2, sixF3)
    satisfying Claims 3, 5A, 5B, 6, and Füredi's 2 * sixF3 <= 21 * h * (h - 1) strictly satisfy
    2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 <= 6 * d + 2 * h,
    which directly implies |F| < S(n). ZERO decide, ZERO external imports! -/
theorem theorem30_arithmetic_core
    (n d d0 h twoF1 twoF2 sixF3 : Nat)
    (hn : 13 ≤ n)
    (hd_lo : 2 ≤ d)
    (hd_hi : 19 * d ≤ n * n)
    (hd0_le : d0 ≤ d)
    (h_le : h ≤ n - 1)
    (h_deg_coarse : h * (n - 5) ≤ 4 * (d - d0))
    (h_deg_sharp : h * (n - 5) ≤ 2 * (d - d0) + h * (h - 1))
    (h_f1_A : twoF1 ≤ h * (n - 1 - h))
    (h_f1_B : twoF1 ≤ 2 * h + 2 * d0 + h * (h - 1))
    (h_f2 : twoF2 ≤ h * (h - 1))
    (h_f3_triv : sixF3 ≤ h * ((h - 1) * (h - 2)))
    (h_f3_furedi : 2 * sixF3 ≤ 21 * (h * (h - 1))) :
    2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 ≤ 6 * d + 2 * h := by
  let t := d - d0
  have ht_def : d0 + t = d := Nat.add_sub_of_le hd0_le
  by_cases hh0 : h = 0
  · subst hh0
    simp only [Nat.zero_mul] at h_f1_A h_f2 h_f3_triv
    omega
  by_cases hh1 : h = 1
  · subst hh1
    simp only [Nat.one_mul, Nat.sub_self, Nat.mul_zero] at h_deg_sharp h_f2 h_f3_triv h_f1_B
    by_cases hbr : 2 * t ≤ d
    · omega
    · omega
  have hh2 : 2 ≤ h := by omega
  have hBranchA : 8 * t + 14 * h + 6 * twoF2 + 2 * sixF3 + 10 ≤ 8 * d →
      2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 ≤ 6 * d + 2 * h := by
    intro hA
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
    omega
  have hBranchB : 4 * d + 8 * h + 6 * (h * (h - 1)) + 6 * twoF2 + 2 * sixF3 + 10 ≤ 16 * t →
      2 * d0 + 3 * twoF1 + 3 * twoF2 + sixF3 + 5 ≤ 6 * d + 2 * h := by
    intro hB
    omega
  by_cases hn50 : 50 ≤ n
  · have h_19h_le : 19 * (h * (n - 5)) ≤ 4 * (n * n) := by
      calc 19 * (h * (n - 5))
          ≤ 19 * (4 * t) := Nat.mul_le_mul_left 19 h_deg_coarse
        _ ≤ 19 * (4 * d) := Nat.mul_le_mul_left 19 (by omega)
        _ = 4 * (19 * d) := Nat.mul_left_comm 19 4 d
        _ ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 hd_hi
    have hh_24 : 100 * h ≤ 24 * n := by
      have h1 : 9 * n ≤ 10 * (n - 5) := by omega
      have h2 : 171 * (h * n) ≤ 40 * (n * n) := by
        calc 171 * (h * n)
            = 19 * (h * (9 * n)) := by
              rw [Nat.mul_left_comm h 9 n, ← Nat.mul_assoc 19 9 (h * n)]
          _ ≤ 19 * (h * (10 * (n - 5))) :=
              Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left h h1)
          _ = 10 * (19 * (h * (n - 5))) := by
              rw [Nat.mul_left_comm h 10 (n - 5), Nat.mul_left_comm 19 10 (h * (n - 5))]
          _ ≤ 10 * (4 * (n * n)) := Nat.mul_le_mul_left 10 h_19h_le
          _ = 40 * (n * n) := by rw [← Nat.mul_assoc]
      have h3 : 171 * h ≤ 40 * n := by
        have h2' : (171 * h) * n ≤ (40 * n) * n := by
          rw [Nat.mul_assoc 171 h n, Nat.mul_assoc 40 n n]; exact h2
        exact Nat.le_of_mul_le_mul_right h2' (by omega)
      omega
    have h_sharp_sub : h * (n - 4 - h) ≤ 2 * t := by
      have h1 : h * (n - 4 - h) + h * (h - 1) = h * (n - 5) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have h_n4h_1 : 17 * n ≤ 25 * (n - 4 - h) := by omega
    have hh_31 : 200 * h ≤ 31 * n := by
      have h1 : 323 * (h * n) ≤ 50 * (n * n) := by
        calc 323 * (h * n)
            = 19 * (h * (17 * n)) := by
              rw [Nat.mul_left_comm h 17 n, ← Nat.mul_assoc 19 17 (h * n)]
          _ ≤ 19 * (h * (25 * (n - 4 - h))) :=
              Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left h h_n4h_1)
          _ = 25 * (19 * (h * (n - 4 - h))) := by
              rw [Nat.mul_left_comm h 25 (n - 4 - h), Nat.mul_left_comm 19 25 (h * (n - 4 - h))]
          _ ≤ 25 * (19 * (2 * t)) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left 19 h_sharp_sub)
          _ ≤ 25 * (19 * (2 * d)) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left 19 (by omega))
          _ = 50 * (19 * d) := by
              rw [Nat.mul_left_comm 19 2 d, ← Nat.mul_assoc]
          _ ≤ 50 * (n * n) := Nat.mul_le_mul_left 50 hd_hi
      have h2 : 323 * h ≤ 50 * n := by
        have h1' : (323 * h) * n ≤ (50 * n) * n := by
          rw [Nat.mul_assoc 323 h n, Nat.mul_assoc 50 n n]; exact h1
        exact Nat.le_of_mul_le_mul_right h1' (by omega)
      omega
    have h_n4h_2 : 153 * n ≤ 200 * (n - 4 - h) := by omega
    have h_key11 : 11 * d ≤ (n - 4 - h) * (n - 4 - h) := by
      have hsq : 153 * 153 * (n * n) ≤ 200 * 200 * ((n - 4 - h) * (n - 4 - h)) := by
        have e1 : (153 * n) * (153 * n) ≤ (200 * (n - 4 - h)) * (200 * (n - 4 - h)) :=
          mul_le_mul_of_le h_n4h_2 h_n4h_2
        have l1 : (153 * n) * (153 * n) = 153 * 153 * (n * n) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm n 153 n, ← Nat.mul_assoc]
        have r1 : (200 * (n - 4 - h)) * (200 * (n - 4 - h)) =
            200 * 200 * ((n - 4 - h) * (n - 4 - h)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (n - 4 - h) 200 (n - 4 - h), ← Nat.mul_assoc]
        rw [l1, r1] at e1; exact e1
      have hcomb : 440000 * d ≤ 40000 * ((n - 4 - h) * (n - 4 - h)) := by
        calc 440000 * d
            ≤ 444771 * d := Nat.mul_le_mul_right d (by omega)
          _ = 153 * 153 * (19 * d) := by rw [← Nat.mul_assoc]
          _ ≤ 153 * 153 * (n * n) := Nat.mul_le_mul_left (153 * 153) hd_hi
          _ ≤ 200 * 200 * ((n - 4 - h) * (n - 4 - h)) := hsq
          _ = 40000 * ((n - 4 - h) * (n - 4 - h)) := rfl
      have hcomb' : 40000 * (11 * d) ≤ 40000 * ((n - 4 - h) * (n - 4 - h)) := by
        rw [← Nat.mul_assoc]; exact hcomb
      exact Nat.le_of_mul_le_mul_left hcomb' (by omega)
    have h_11h2d : 11 * (h * h) * d ≤ 4 * (t * t) := by
      have hsq : (h * (n - 4 - h)) * (h * (n - 4 - h)) ≤ (2 * t) * (2 * t) :=
        mul_le_mul_of_le h_sharp_sub h_sharp_sub
      have l1 : (h * (n - 4 - h)) * (h * (n - 4 - h)) = (h * h) * ((n - 4 - h) * (n - 4 - h)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (n - 4 - h) h (n - 4 - h), ← Nat.mul_assoc]
      have r1 : (2 * t) * (2 * t) = 4 * (t * t) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm t 2 t, ← Nat.mul_assoc]
      rw [l1, r1] at hsq
      calc 11 * (h * h) * d
          = (h * h) * (11 * d) := by
            rw [Nat.mul_comm 11 (h * h), Nat.mul_assoc]
        _ ≤ (h * h) * ((n - 4 - h) * (n - 4 - h)) := Nat.mul_le_mul_left (h * h) h_key11
        _ ≤ 4 * (t * t) := hsq
    by_cases hbr : 2 * t ≤ d
    · apply hBranchA
      have h_4t2 : 4 * (t * t) ≤ d * d := by
        have e := mul_le_mul_of_le hbr hbr
        have l1 : (2 * t) * (2 * t) = 4 * (t * t) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm t 2 t, ← Nat.mul_assoc]
        rw [l1] at e; exact e
      have h_11h2 : 11 * (h * h) ≤ d := by
        have h1 : (11 * (h * h)) * d ≤ d * d := Nat.le_trans h_11h2d h_4t2
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have h_h2 : h * (h - 1) + h = h * h := by
        have : h * (h - 1) + h * 1 = h * h := by rw [← Nat.mul_add]; congr 1; omega
        omega
      omega
    · apply hBranchB
      have h_quad : 12 * (t * t) + 4 * (d * d) ≤ 16 * (t * d) := by
        have h1 : 3 * (t * t) + d * d ≤ 4 * (t * d) := by
          have e1 : (d - t) * (3 * t - d) + (d - t) * d = (d - t) * (3 * t) := by
            rw [← Nat.mul_add]; congr 1; omega
          have e2 : (d - t) * d + t * d = d * d := by
            rw [← Nat.add_mul]; congr 1; omega
          have e3 : (d - t) * (3 * t) + t * (3 * t) = d * (3 * t) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e4 : t * (3 * t) = 3 * (t * t) := Nat.mul_left_comm t 3 t
          have e5 : d * (3 * t) = 3 * (t * d) := by
            rw [Nat.mul_left_comm d 3 t, Nat.mul_comm d t]
          omega
        omega
      have h_33h2d : 33 * (h * h) * d ≤ 12 * (t * t) := by
        have e := Nat.mul_le_mul_left 3 h_11h2d
        have l1 : 3 * (11 * (h * h) * d) = 33 * (h * h) * d := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        have r1 : 3 * (4 * (t * t)) = 12 * (t * t) := by rw [← Nat.mul_assoc]
        rw [l1, r1] at e; exact e
      have h_mul_d : (4 * d + 33 * (h * h)) * d ≤ (16 * t) * d := by
        rw [Nat.add_mul, Nat.mul_assoc 4 d d, Nat.mul_assoc 16 t d]
        omega
      have h_div_d : 4 * d + 33 * (h * h) ≤ 16 * t :=
        Nat.le_of_mul_le_mul_right h_mul_d (by omega)
      have h_h2 : h * (h - 1) + h = h * h := by
        have : h * (h - 1) + h * 1 = h * h := by rw [← Nat.mul_add]; congr 1; omega
        omega
      omega
  · have hn49 : n ≤ 49 := by omega
    have hh6 : h ≤ 6 := by
      by_cases h7 : h ≤ 6
      · exact h7
      · exfalso
        have hh7 : 7 ≤ h := by omega
        have hcoarse : 19 * (h * (n - 5)) ≤ 4 * (n * n) := by
          calc 19 * (h * (n - 5))
              ≤ 19 * (4 * t) := Nat.mul_le_mul_left 19 h_deg_coarse
            _ ≤ 19 * (4 * d) := Nat.mul_le_mul_left 19 (by omega)
            _ = 4 * (19 * d) := Nat.mul_left_comm 19 4 d
            _ ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 hd_hi
        by_cases hn27 : n ≤ 27
        · have hq := quad_le_on_interval (A := 4) (B := 133) (C := 666) (lo := 13) (hi := 27)
            hn hn27 (by omega) (by omega)
          have h1 : 133 * (n - 5) ≤ 19 * (h * (n - 5)) := by
            have e : 7 * (n - 5) ≤ h * (n - 5) := Nat.mul_le_mul_right (n - 5) hh7
            have e2 := Nat.mul_le_mul_left 19 e
            rw [← Nat.mul_assoc] at e2; exact e2
          omega
        · have hn28 : 28 ≤ n := by omega
          by_cases hh12 : 12 ≤ h
          · have hq := quad_le_on_interval (A := 4) (B := 228) (C := 1141) (lo := 28) (hi := 49)
              hn28 hn49 (by omega) (by omega)
            have h1 : 228 * (n - 5) ≤ 19 * (h * (n - 5)) := by
              have e : 12 * (n - 5) ≤ h * (n - 5) := Nat.mul_le_mul_right (n - 5) hh12
              have e2 := Nat.mul_le_mul_left 19 e
              rw [← Nat.mul_assoc] at e2; exact e2
            omega
          · have h_sharp_sub : h * (n - 4 - h) ≤ 2 * t := by
              have h1 : h * (n - 4 - h) + h * (h - 1) = h * (n - 5) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            have hsharp : 19 * (h * (n - 4 - h)) ≤ 2 * (n * n) := by
              calc 19 * (h * (n - 4 - h))
                  ≤ 19 * (2 * t) := Nat.mul_le_mul_left 19 h_sharp_sub
                _ ≤ 19 * (2 * d) := Nat.mul_le_mul_left 19 (by omega)
                _ = 2 * (19 * d) := Nat.mul_left_comm 19 2 d
                _ ≤ 2 * (n * n) := Nat.mul_le_mul_left 2 hd_hi
            have hmin7 : 7 * (n - 11) ≤ h * (n - 4 - h) := by
              have e1 : (h - 7) * (n - 11 - h) + (h - 7) * h = (h - 7) * (n - 11) := by
                rw [← Nat.mul_add]; congr 1; omega
              have e2 : (h - 7) * (n - 11) + 7 * (n - 11) = h * (n - 11) := by
                rw [← Nat.add_mul]; congr 1; omega
              have e3 : h * (n - 4 - h) + h * (h - 7) = h * (n - 11) := by
                rw [← Nat.mul_add]; congr 1; omega
              have e4 : (h - 7) * h = h * (h - 7) := Nat.mul_comm (h - 7) h
              omega
            have hq := quad_le_on_interval (A := 2) (B := 133) (C := 1464) (lo := 28) (hi := 49)
              hn28 hn49 (by omega) (by omega)
            have h1 : 133 * (n - 11) ≤ 19 * (h * (n - 4 - h)) := by
              have e := Nat.mul_le_mul_left 19 hmin7
              rw [← Nat.mul_assoc] at e; exact e
            omega
    have hcases : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · by_cases hbr : 2 * t ≤ d
      · apply hBranchA; omega
      · apply hBranchB; omega
    · have h57 : 57 * (n - 7) ≤ 2 * (n * n) := by
        have h1 : 3 * (n - 7) ≤ 2 * t := by omega
        have h2 : 19 * (3 * (n - 7)) ≤ 19 * (2 * d) := Nat.mul_le_mul_left 19 (by omega)
        have l1 : 19 * (3 * (n - 7)) = 57 * (n - 7) := by rw [← Nat.mul_assoc]
        have r1 : 19 * (2 * d) = 2 * (19 * d) := Nat.mul_left_comm 19 2 d
        rw [l1, r1] at h2
        exact Nat.le_trans h2 (Nat.mul_le_mul_left 2 hd_hi)
      have hn15 : 15 ≤ n := by
        by_cases h13 : n = 13
        · subst h13; omega
        · by_cases h14 : n = 14
          · subst h14; omega
          · omega
      by_cases hbr : 2 * t ≤ d
      · apply hBranchA
        by_cases h15 : n = 15
        · subst h15; omega
        · omega
      · apply hBranchB
        by_cases ht15 : 15 ≤ t
        · omega
        · have hn16 : n ≤ 16 := by omega
          have h16 : n * n ≤ 16 * 16 := mul_le_mul_of_le hn16 hn16
          omega
    · have h38 : 38 * (n - 8) ≤ n * n := by
        have h1 : 4 * (n - 8) ≤ 2 * t := by omega
        have h2 : 19 * (2 * (n - 8)) ≤ 19 * d := Nat.mul_le_mul_left 19 (by omega)
        rw [← Nat.mul_assoc] at h2
        exact Nat.le_trans h2 hd_hi
      have hn25 : 25 ≤ n := by
        by_cases h24 : n ≤ 24
        · have hq := quad_le_on_interval (A := 1) (B := 38) (C := 305) (lo := 13) (hi := 24)
            hn h24 (by omega) (by omega)
          omega
        · omega
      by_cases hbr : 2 * t ≤ d
      · exfalso
        have h76 : 76 * (n - 8) ≤ n * n := by
          have h2 : 19 * (4 * (n - 8)) ≤ 19 * d := Nat.mul_le_mul_left 19 (by omega)
          rw [← Nat.mul_assoc] at h2
          exact Nat.le_trans h2 hd_hi
        have hq := quad_le_on_interval (A := 1) (B := 76) (C := 609) (lo := 25) (hi := 49)
          hn25 hn49 (by omega) (by omega)
        omega
      · apply hBranchB
        omega
    · have h95 : 95 * (n - 9) ≤ 2 * (n * n) := by
        have h1 : 5 * (n - 9) ≤ 2 * t := by omega
        have h2 : 19 * (5 * (n - 9)) ≤ 19 * (2 * d) := Nat.mul_le_mul_left 19 (by omega)
        have l1 : 19 * (5 * (n - 9)) = 95 * (n - 9) := by rw [← Nat.mul_assoc]
        have r1 : 19 * (2 * d) = 2 * (19 * d) := Nat.mul_left_comm 19 2 d
        rw [l1, r1] at h2
        exact Nat.le_trans h2 (Nat.mul_le_mul_left 2 hd_hi)
      have hn35 : 35 ≤ n := by
        by_cases h34 : n ≤ 34
        · have hq := quad_le_on_interval (A := 2) (B := 95) (C := 856) (lo := 13) (hi := 34)
            hn h34 (by omega) (by omega)
          omega
        · omega
      by_cases hbr : 2 * t ≤ d
      · exfalso
        have h95' : 95 * (n - 9) ≤ n * n := by
          have h2 : 19 * (5 * (n - 9)) ≤ 19 * d := Nat.mul_le_mul_left 19 (by omega)
          rw [← Nat.mul_assoc] at h2
          exact Nat.le_trans h2 hd_hi
        have hq := quad_le_on_interval (A := 1) (B := 95) (C := 856) (lo := 35) (hi := 49)
          hn35 hn49 (by omega) (by omega)
        omega
      · apply hBranchB
        omega
    · have h57 : 57 * (n - 10) ≤ n * n := by
        have h1 : 3 * (n - 10) ≤ t := by omega
        have h2 : 19 * (3 * (n - 10)) ≤ 19 * d := Nat.mul_le_mul_left 19 (by omega)
        rw [← Nat.mul_assoc] at h2
        exact Nat.le_trans h2 hd_hi
      have hn44 : 44 ≤ n := by
        by_cases h43 : n ≤ 43
        · have hq := quad_le_on_interval (A := 1) (B := 57) (C := 571) (lo := 13) (hi := 43)
            hn h43 (by omega) (by omega)
          omega
        · omega
      by_cases hbr : 2 * t ≤ d
      · exfalso
        have h114 : 114 * (n - 10) ≤ n * n := by
          have h2 : 19 * (6 * (n - 10)) ≤ 19 * d := Nat.mul_le_mul_left 19 (by omega)
          rw [← Nat.mul_assoc] at h2
          exact Nat.le_trans h2 hd_hi
        have hq := quad_le_on_interval (A := 1) (B := 114) (C := 1141) (lo := 44) (hi := 49)
          hn44 hn49 (by omega) (by omega)
        omega
      · apply hBranchB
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

/-- Teorem 30 (In-File Quadratic Star-Stability, 19 * d <= n^2 for ALL n >= 13):
    Included directly so Teorem 31E composes 31D into Teorem 30 inside a single self-contained file. -/
theorem theorem30_end_to_end_quadratic_star_stability
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hd_hi : 19 * (countPairs V' V' (isM v0 inF) / 2) ≤ (V'.length + 1) * (V'.length + 1))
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
  exact theorem30_arithmetic_core n d d0 H.length
    (countTriples H R R inF) (countTriples H H R inF) (countTriples H H H inF)
    hn hd_lo hd_hi
    (by have h1 := hc3.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by dsimp [n]; omega)
    (by rw [hn5]; have h1 := hc3.2.1; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [hn5]; have h1 := hc3.2.2; dsimp only [twoD, twoD0, d, d0, H, R] at h1 h2d h2d0 ⊢; omega)
    (by rw [← hR_eq]; exact hc5A)
    (by dsimp only [twoD0] at h2d0; rw [h2d0]; exact hc5B)
    hc6.1 hc6.2 h_furedi

/-- Teorem 31E (Single-File Unconditional Quadratic Star-Stability for ALL 13 <= n <= 103):
    Directly composes Teorem 31D into Teorem 30 in-file: for ALL 13 <= n <= 103 and
    2 <= d <= floor(n^2 / 19), |F| < S(n) holds UNCONDITIONALLY with ZERO Füredi assumption! -/
theorem theorem31E_end_to_end_unconditional_quadratic_n_le_103
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn_lo : 13 ≤ V'.length + 1)
    (hn_hi : V'.length + 1 ≤ 103)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hd_hi : 19 * (countPairs V' V' (isM v0 inF) / 2) ≤ (V'.length + 1) * (V'.length + 1)) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 :=
  theorem30_end_to_end_quadratic_star_stability V' v0 inF hnd hv0 hG hF hn_lo hd_lo hd_hi
    (theorem31D_furedi_discharge_n_le_103 V' v0 inF hnd hv0 hG hF hn_lo hn_hi hd_hi)

/-- Teorem 31F (Single-File Unconditional Global Heavy-Vertex Star-Stability for ALL 13 <= n <= 113):
    For ALL 13 <= n <= 113, ALL d >= 2 (NO upper bound on d!), and 35 * h <= 4 * n,
    4 * n <= 452 < 455 = 35 * 13 forces h <= 12, so |F| < S(n) holds with ZERO Füredi assumption! -/
theorem theorem31F_end_to_end_unconditional_global_heavy_n_le_113
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Graph3 inF) (hF : E643Free inF)
    (hn_lo : 13 ≤ V'.length + 1)
    (hn_hi : V'.length + 1 ≤ 113)
    (hd_lo : 2 ≤ countPairs V' V' (isM v0 inF) / 2)
    (hh_bound : 35 * (V'.filter (inH V' v0 inF)).length ≤ 4 * (V'.length + 1)) :
    countPairs V' V' (isL v0 inF) / 2 + countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 :=
  theorem31C_end_to_end_furedi_free_global_heavy V' v0 inF hnd hv0 hG hF hn_lo hd_lo hh_bound
    (Or.inl (by omega))


end AlpLab.E643.Teorem31

/-
  Erdős Problem #643 (t = 3) — Pure-Init Lean 4 Formalization of Füredi (1984)
  Füredi (1984) Theorem 1.2 (r = 3): |F| ≤ (7/2) * C(h, 2)
  Pure-Init Lean 4 Formalization:
    - ZERO external imports (pure Lean 4 Init)
    - ZERO sorry, ZERO admit, ZERO decide, ZERO native_decide, ZERO custom axioms
    - Proves for any finite E643Free 3-uniform hypergraph (H, inF):
        2 * countTriples H H H inF ≤ 21 * (H.length * (H.length - 1))
    - Proof architecture:
        1. Pikhurko–Verstraëte (2009) Lemma 3 (bipartite C4-free subgraph deleting ≤ |D(G)| edges)
        2. Füredi (1984) Lemma 4.4–4.5 (family of C4-free bipartite graphs without 2-matching intersection or 2-2 C4)
        3. 3-partite bound: 2 * |M| ≤ t(a+b) + t(t-1) + 2a(a-1) + 2b(b-1)
        4. Exact 3-coloring averaging over all 3^h partitions (T, A, B) of H (zero factorials, zero real numbers)
-/

namespace AlpLab.E643.Furedi1984

/-! ## Section 1: Core Definitions (Exact Match with Teorem 30 / Teorem 31) -/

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

theorem Graph3.ne_of_true {inF} (hG : Graph3 inF) {a b c : Nat} (h : inF a b c = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab; rw [hG.irr12] at h; cases h
  · intro hac; subst hac; rw [hG.sym23, hG.irr12] at h; cases h
  · intro hbc; subst hbc; rw [hG.sym13, hG.irr12] at h; cases h

def countPairs (A B : List Nat) (p : Nat → Nat → Bool) : Nat :=
  (A.map (fun x => (B.filter (fun y => p x y)).length)).sum

def countTriples (A B C : List Nat) (q : Nat → Nat → Nat → Bool) : Nat :=
  (A.map (fun x => countPairs B C (fun y z => q x y z))).sum

/-! ## Section 2: Pure-Init List Counting Library -/

theorem sum_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_const {α : Type} (c : Nat) (xs : List α) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem sum_map_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_eq {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem filter_length_eq_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih] <;> omega

theorem filter_false_length {α : Type} (xs : List α) : (xs.filter (fun _ => false)).length = 0 := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem filter_length_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  rw [filter_length_eq_sum, filter_length_eq_sum]
  apply sum_map_le
  intro x hx
  cases hp : p x
  · simp
  · have hq := h x hx hp; simp [hq]

theorem filter_length_add_of_disj {α : Type} (xs : List α) (p r q : α → Bool)
    (hdisj : ∀ x ∈ xs, p x = true → r x = false)
    (hsub : ∀ x ∈ xs, (p x = true ∨ r x = true) → q x = true) :
    (xs.filter p).length + (xs.filter r).length ≤ (xs.filter q).length := by
  rw [filter_length_eq_sum, filter_length_eq_sum, filter_length_eq_sum, ← sum_map_add]
  apply sum_map_le
  intro x hx
  cases hp : p x
  · cases hr : r x
    · simp
    · have hq := hsub x hx (Or.inr hr); simp [hq]
  · have hr := hdisj x hx hp
    have hq := hsub x hx (Or.inl hp)
    simp [hr, hq]

theorem filter_length_split {α : Type} (xs : List α) (p r : α → Bool) :
    (xs.filter p).length =
      (xs.filter (fun x => p x && !r x)).length + (xs.filter (fun x => p x && r x)).length := by
  rw [filter_length_eq_sum, filter_length_eq_sum, filter_length_eq_sum, ← sum_map_add]
  apply sum_map_eq
  intro x _
  cases p x <;> cases r x <;> simp

theorem filter_length_eq_one_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (ha : a ∈ xs) :
    (xs.filter (fun x => x == a)).length = 1 := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · have h0 : (ys.filter (fun x => x == a)).length = 0 := by
        rw [filter_length_eq_sum]
        have : ∀ x ∈ ys, (if (x == a) = true then 1 else 0) = 0 := by
          intro x hx
          have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
          simp [hne]
        rw [sum_map_eq _ (fun _ => 0) ys this, sum_map_const]; simp
      simp [h0]
    · have hne : y ≠ a := fun h => hnd'.1 (h ▸ ha')
      have hbeq : (y == a) = false := beq_false_of_ne hne
      simp [hbeq, ih hnd'.2 ha']

theorem filter_length_ne_nodup (xs : List Nat) (hnd : xs.Nodup) (a : Nat) (ha : a ∈ xs) :
    (xs.filter (fun x => x != a)).length = xs.length - 1 := by
  have hsplit := filter_length_split xs (fun _ => true) (fun x => x == a)
  have h1 : (xs.filter (fun _ => true)).length = xs.length := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp
  have h2 : (xs.filter (fun x => true && !(x == a))).length = (xs.filter (fun x => x != a)).length := by
    simp [bne]
  have h3 : (xs.filter (fun x => true && (x == a))).length = 1 := by
    have : (fun x => true && (x == a)) = (fun x => x == a) := by funext x; simp
    rw [this]; exact filter_length_eq_one_of_nodup xs hnd a ha
  omega

theorem countPairs_swap (A B : List Nat) (p : Nat → Nat → Bool) :
    countPairs A B p = countPairs B A (fun y x => p x y) := by
  unfold countPairs
  have h1 : (A.map (fun x => (B.filter (fun y => p x y)).length)).sum =
      (A.map (fun x => (B.map (fun y => if p x y then 1 else 0)).sum)).sum := by
    apply sum_map_eq; intro x _; exact filter_length_eq_sum B (fun y => p x y)
  have h2 : (B.map (fun y => (A.filter (fun x => p x y)).length)).sum =
      (B.map (fun y => (A.map (fun x => if p x y then 1 else 0)).sum)).sum := by
    apply sum_map_eq; intro y _; exact filter_length_eq_sum A (fun x => p x y)
  rw [h1, h2, sum_map_swap]

theorem countPairs_le_of_imp (A B : List Nat) (p q : Nat → Nat → Bool)
    (h : ∀ a ∈ A, ∀ b ∈ B, p a b = true → q a b = true) :
    countPairs A B p ≤ countPairs A B q := by
  unfold countPairs
  apply sum_map_le
  intro a ha
  exact filter_length_le_of_imp B (fun b => p a b) (fun b => q a b) (fun b hb => h a ha b hb)

theorem countPairs_add_of_disj (A B : List Nat) (p r q : Nat → Nat → Bool)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, p a b = true → r a b = false)
    (hsub : ∀ a ∈ A, ∀ b ∈ B, (p a b = true ∨ r a b = true) → q a b = true) :
    countPairs A B p + countPairs A B r ≤ countPairs A B q := by
  unfold countPairs
  rw [← sum_map_add]
  apply sum_map_le
  intro a ha
  exact filter_length_add_of_disj B (fun b => p a b) (fun b => r a b) (fun b => q a b)
    (fun b hb => hdisj a ha b hb) (fun b hb => hsub a ha b hb)

theorem countPairs_split (A B : List Nat) (p r : Nat → Nat → Bool) :
    countPairs A B p =
      countPairs A B (fun a b => p a b && !r a b) + countPairs A B (fun a b => p a b && r a b) := by
  unfold countPairs
  rw [← sum_map_add]
  apply sum_map_eq
  intro a _
  exact filter_length_split B (fun b => p a b) (fun b => r a b)

theorem countPairs_ne_self (A : List Nat) (hA : A.Nodup) :
    countPairs A A (fun x y => x != y) = A.length * (A.length - 1) := by
  unfold countPairs
  have h : ∀ x ∈ A, (A.filter (fun y => x != y)).length = A.length - 1 := by
    intro x hx
    have hcomm : (fun y => x != y) = (fun y => y != x) := by
      funext y; by_cases hxy : x = y
      · subst hxy; simp
      · rw [bne_iff_ne.mpr hxy, bne_iff_ne.mpr (Ne.symm hxy)]
    rw [hcomm]
    exact filter_length_ne_nodup A hA x hx
  rw [sum_map_eq _ (fun _ => A.length - 1) A h, sum_map_const]

theorem countPairs_le_ne_self (A : List Nat) (hA : A.Nodup) (p : Nat → Nat → Bool)
    (hirr : ∀ x ∈ A, p x x = false) :
    countPairs A A p ≤ A.length * (A.length - 1) := by
  rw [← countPairs_ne_self A hA]
  apply countPairs_le_of_imp
  intro a ha b hb hp
  by_cases hab : a = b
  · subst hab; rw [hirr a ha] at hp; cases hp
  · exact bne_iff_ne.mpr hab

theorem countPairs_filter_single_right (A B : List Nat) (hB : B.Nodup) (v : Nat) (hv : v ∈ B)
    (q : Nat → Bool) :
    countPairs A B (fun a b => q a && (b == v)) = (A.filter q).length := by
  unfold countPairs
  rw [filter_length_eq_sum]
  apply sum_map_eq
  intro a _
  cases hqa : q a
  · simp [hqa, filter_false_length]
  · simp only [hqa, Bool.true_and, ↓reduceIte]
    exact filter_length_eq_one_of_nodup B hB v hv

theorem countPairs_filter_single_left (A B : List Nat) (hA : A.Nodup) (u : Nat) (hu : u ∈ A)
    (q : Nat → Bool) :
    countPairs A B (fun a b => (a == u) && q b) = (B.filter q).length := by
  rw [countPairs_swap]
  have hcomm : (fun b a => (a == u) && q b) = (fun b a => q b && (a == u)) := by
    funext b a; exact Bool.and_comm _ _
  rw [hcomm]
  exact countPairs_filter_single_right B A hA u hu q

theorem sum_countPairs_disj (T A B : List Nat) (p : Nat → Nat → Nat → Bool) (q : Nat → Nat → Bool)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ a ∈ A, ∀ b ∈ B, p i a b = true → p j a b = false)
    (hsub : ∀ i ∈ T, ∀ a ∈ A, ∀ b ∈ B, p i a b = true → q a b = true)
    (hT : T.Nodup) :
    (T.map (fun i => countPairs A B (p i))).sum ≤ countPairs A B q := by
  induction T generalizing q with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnd := List.nodup_cons.mp hT
    let q' : Nat → Nat → Bool := fun a b => q a b && !(p t a b)
    have hih : (ts.map (fun i => countPairs A B (p i))).sum ≤ countPairs A B q' := by
      apply ih
      · intro i hi j hj hij a ha b hb hp
        exact hdisj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hij a ha b hb hp
      · intro i hi a ha b hb hp
        have hq := hsub i (List.mem_cons_of_mem _ hi) a ha b hb hp
        have hne : i ≠ t := fun h => hnd.1 (h ▸ hi)
        have hpt := hdisj i (List.mem_cons_of_mem _ hi) t List.mem_cons_self hne a ha b hb hp
        simp [q', hq, hpt]
      · exact hnd.2
    have hcomb : countPairs A B (p t) + countPairs A B q' ≤ countPairs A B q := by
      apply countPairs_add_of_disj
      · intro a _ b _ hpt; simp [q', hpt]
      · intro a ha b hb h
        rcases h with hpt | hq'
        · exact hsub t List.mem_cons_self a ha b hb hpt
        · simp only [q', Bool.and_eq_true] at hq'; exact hq'.1
    omega

/-! ## Section 3: Piece 1 — Pikhurko–Verstraëte Lemma 3 (Bipartite C4-Free Subgraph) -/

def diagA (B : List Nat) (g : Nat → Nat → Bool) (u x : Nat) : Bool :=
  (u != x) && B.any (fun v1 => g u v1 && g x v1 && B.any (fun v2 => (v1 != v2) && g u v2 && g x v2))

def diagB (A : List Nat) (g : Nat → Nat → Bool) (v y : Nat) : Bool :=
  (v != y) && A.any (fun u1 => g u1 v && g u1 y && A.any (fun u2 => (u1 != u2) && g u2 v && g u2 y))

def c4Free (A B : List Nat) (g : Nat → Nat → Bool) : Prop :=
  ∀ u ∈ A, ∀ x ∈ A, ∀ v ∈ B, ∀ y ∈ B,
    u ≠ x → v ≠ y → g u v = true → g x v = true → g x y = true → g u y = true → False

theorem diagA_iff {B g u x} :
    diagA B g u x = true ↔
      u ≠ x ∧ ∃ v1 ∈ B, ∃ v2 ∈ B, v1 ≠ v2 ∧ g u v1 = true ∧ g x v1 = true ∧ g u v2 = true ∧ g x v2 = true := by
  unfold diagA
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  constructor
  · rintro ⟨hux, v1, hv1, ⟨h1, h2⟩, v2, hv2, ⟨h12, h3⟩, h4⟩
    exact ⟨hux, v1, hv1, v2, hv2, h12, h1, h2, h3, h4⟩
  · rintro ⟨hux, v1, hv1, v2, hv2, h12, h1, h2, h3, h4⟩
    exact ⟨hux, v1, hv1, ⟨h1, h2⟩, v2, hv2, ⟨h12, h3⟩, h4⟩

theorem diagB_iff {A g v y} :
    diagB A g v y = true ↔
      v ≠ y ∧ ∃ u1 ∈ A, ∃ u2 ∈ A, u1 ≠ u2 ∧ g u1 v = true ∧ g u1 y = true ∧ g u2 v = true ∧ g u2 y = true := by
  unfold diagB
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  constructor
  · rintro ⟨hvy, u1, hu1, ⟨h1, h2⟩, u2, hu2, ⟨h12, h3⟩, h4⟩
    exact ⟨hvy, u1, hu1, u2, hu2, h12, h1, h2, h3, h4⟩
  · rintro ⟨hvy, u1, hu1, u2, hu2, h12, h1, h2, h3, h4⟩
    exact ⟨hvy, u1, hu1, ⟨h1, h2⟩, u2, hu2, ⟨h12, h3⟩, h4⟩

theorem diagA_symm {B g u x} (h : diagA B g u x = true) : diagA B g x u = true := by
  rw [diagA_iff] at h ⊢
  rcases h with ⟨hux, v1, hv1, v2, hv2, h12, h1, h2, h3, h4⟩
  exact ⟨hux.symm, v1, hv1, v2, hv2, h12, h2, h1, h4, h3⟩

theorem diagB_symm {A g v y} (h : diagB A g v y = true) : diagB A g y v = true := by
  rw [diagB_iff] at h ⊢
  rcases h with ⟨hvy, u1, hu1, u2, hu2, h12, h1, h2, h3, h4⟩
  exact ⟨hvy.symm, u1, hu1, u2, hu2, h12, h2, h1, h4, h3⟩

theorem diagA_mono {B g1 g} (hsub : ∀ a b, g1 a b = true → g a b = true) {u x}
    (h : diagA B g1 u x = true) : diagA B g u x = true := by
  rw [diagA_iff] at h ⊢
  rcases h with ⟨hux, v1, hv1, v2, hv2, h12, h1, h2, h3, h4⟩
  exact ⟨hux, v1, hv1, v2, hv2, h12, hsub _ _ h1, hsub _ _ h2, hsub _ _ h3, hsub _ _ h4⟩

theorem diagB_mono {A g1 g} (hsub : ∀ a b, g1 a b = true → g a b = true) {v y}
    (h : diagB A g1 v y = true) : diagB A g v y = true := by
  rw [diagB_iff] at h ⊢
  rcases h with ⟨hvy, u1, hu1, u2, hu2, h12, h1, h2, h3, h4⟩
  exact ⟨hvy, u1, hu1, u2, hu2, h12, hsub _ _ h1, hsub _ _ h2, hsub _ _ h3, hsub _ _ h4⟩

private theorem killed_symm_pairs (L : List Nat) (hL : L.Nodup) (p1 p : Nat → Nat → Bool)
    (v : Nat) (hv : v ∈ L) (q : Nat → Bool)
    (hsub : ∀ a ∈ L, ∀ b ∈ L, p1 a b = true → p a b = true)
    (hq_ne : q v = false)
    (hq_in : ∀ y ∈ L, q y = true → p v y = true ∧ p y v = true)
    (hq_out : ∀ y ∈ L, q y = true → p1 v y = false ∧ p1 y v = false) :
    countPairs L L p1 + 2 * (L.filter q).length ≤ countPairs L L p := by
  let r : Nat → Nat → Bool := fun a b => ((a == v) && q b) || ((b == v) && q a)
  have hdisj : ∀ a ∈ L, ∀ b ∈ L, p1 a b = true → r a b = false := by
    intro a ha b hb hp1
    simp only [r, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    constructor
    · by_cases hav : a = v
      · subst hav; right
        cases hqb : q b
        · rfl
        · exfalso; have := (hq_out b hb hqb).1; rw [hp1] at this; cases this
      · left; exact beq_false_of_ne hav
    · by_cases hbv : b = v
      · subst hbv; right
        cases hqa : q a
        · rfl
        · exfalso; have := (hq_out a ha hqa).2; rw [hp1] at this; cases this
      · left; exact beq_false_of_ne hbv
  have hsub' : ∀ a ∈ L, ∀ b ∈ L, (p1 a b = true ∨ r a b = true) → p a b = true := by
    intro a ha b hb h
    rcases h with hp1 | hr
    · exact hsub a ha b hb hp1
    · simp only [r, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
      rcases hr with ⟨rfl, hqb⟩ | ⟨rfl, hqa⟩
      · exact (hq_in b hb hqb).1
      · exact (hq_in a ha hqa).2
  have hcomb := countPairs_add_of_disj L L p1 r p hdisj hsub'
  have hr_ge : countPairs L L r ≥ 2 * (L.filter q).length := by
    let r1 : Nat → Nat → Bool := fun a b => (a == v) && q b
    let r2 : Nat → Nat → Bool := fun a b => q a && (b == v)
    have hr12_disj : ∀ a ∈ L, ∀ b ∈ L, r1 a b = true → r2 a b = false := by
      intro a _ b _ h1
      simp only [r1, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, hqb⟩
      simp only [r2, hq_ne, Bool.false_and]
    have hr12_sub : ∀ a ∈ L, ∀ b ∈ L, (r1 a b = true ∨ r2 a b = true) → r a b = true := by
      intro a _ b _ h
      rcases h with h1 | h2
      · simp [r, r1] at h1 ⊢; left; exact h1
      · simp [r, r2] at h2 ⊢; right; exact ⟨h2.2, h2.1⟩
    have hsum := countPairs_add_of_disj L L r1 r2 r hr12_disj hr12_sub
    have heq1 : countPairs L L r1 = (L.filter q).length :=
      countPairs_filter_single_left L L hL v hv q
    have heq2 : countPairs L L r2 = (L.filter q).length :=
      countPairs_filter_single_right L L hL v hv q
    omega
  omega

theorem bipartite_c4_free_subgraph (A B : List Nat) (hA : A.Nodup) (hB : B.Nodup) :
    ∀ m : Nat, ∀ g : Nat → Nat → Bool, countPairs A B g ≤ m →
      ∃ g' : Nat → Nat → Bool,
        (∀ a b, g' a b = true → g a b = true) ∧
        c4Free A B g' ∧
        2 * countPairs A B g ≤ 2 * countPairs A B g' + countPairs A A (diagA B g) + countPairs B B (diagB A g) := by
  intro m
  induction m with
  | zero =>
    intro g hm
    refine ⟨g, fun _ _ h => h, ?_, by omega⟩
    intro u hu x _ v hv _ _ _ _ huv _ _ _
    have hpos : 1 ≤ countPairs A B g := by
      have : countPairs A B (fun a b => (a == u) && (b == v)) ≤ countPairs A B g := by
        apply countPairs_le_of_imp
        intro a _ b _ h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩; exact huv
      rw [countPairs_filter_single_left A B hA u hu (fun b => b == v)] at this
      rw [filter_length_eq_one_of_nodup B hB v hv] at this
      exact this
    omega
  | succ m ih =>
    intro g hm
    by_cases hcf : c4Free A B g
    · exact ⟨g, fun _ _ h => h, hcf, by omega⟩
    · have hex : ∃ u ∈ A, ∃ x0 ∈ A, ∃ v ∈ B, ∃ y0 ∈ B,
          u ≠ x0 ∧ v ≠ y0 ∧ g u v = true ∧ g x0 v = true ∧ g x0 y0 = true ∧ g u y0 = true := by
        unfold c4Free at hcf
        have := Classical.not_forall.mp hcf; rcases this with ⟨u, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨hu, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨x0, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨hx0, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨v, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨hv, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨y0, h⟩
        have := Classical.not_forall.mp h; rcases this with ⟨hy0, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨hux0, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨hvy0, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨h1, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨h2, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨h3, h⟩
        have := Classical.not_imp.mp h; rcases this with ⟨h4, _⟩
        exact ⟨u, hu, x0, hx0, v, hv, y0, hy0, hux0, hvy0, h1, h2, h3, h4⟩
      rcases hex with ⟨u, hu, x0, hx0, v, hv, y0, hy0, hux0, hvy0, huv, hx0v, hx0y0, huy0⟩
      let qX : Nat → Bool := fun x => diagA B g u x && g x v
      let qY : Nat → Bool := fun y => diagB A g v y && g u y
      have hX_pos : 1 ≤ (A.filter qX).length := by
        have hdx0 : diagA B g u x0 = true :=
          diagA_iff.mpr ⟨hux0, v, hv, y0, hy0, hvy0, huv, hx0v, huy0, hx0y0⟩
        have hqx0 : qX x0 = true := by simp [qX, hdx0, hx0v]
        have : (A.filter (fun x => x == x0)).length ≤ (A.filter qX).length := by
          apply filter_length_le_of_imp; intro x _ hx; rw [beq_iff_eq.mp hx]; exact hqx0
        rw [filter_length_eq_one_of_nodup A hA x0 hx0] at this; exact this
      have hY_pos : 1 ≤ (B.filter qY).length := by
        have hdy0 : diagB A g v y0 = true :=
          diagB_iff.mpr ⟨hvy0, u, hu, x0, hx0, hux0, huv, huy0, hx0v, hx0y0⟩
        have hqy0 : qY y0 = true := by simp [qY, hdy0, huy0]
        have : (B.filter (fun y => y == y0)).length ≤ (B.filter qY).length := by
          apply filter_length_le_of_imp; intro y _ hy; rw [beq_iff_eq.mp hy]; exact hqy0
        rw [filter_length_eq_one_of_nodup B hB y0 hy0] at this; exact this
      have hqXu : qX u = false := by simp [qX, diagA]
      have hqYv : qY v = false := by simp [qY, diagB]
      by_cases hlt1 : (A.filter qX).length < (B.filter qY).length
      · -- Case 1: |X| < |Y|. Delete (u,v) and {(x,v) : x ∈ X}.
        let del : Nat → Nat → Bool := fun a b => ((a == u) || qX a) && (b == v)
        let g1 : Nat → Nat → Bool := fun a b => g a b && !del a b
        have hsub1 : ∀ a b, g1 a b = true → g a b = true := by
          intro a b h; simp only [g1, Bool.and_eq_true] at h; exact h.1
        have hdel_cnt : countPairs A B (fun a b => g a b && del a b) = 1 + (A.filter qX).length := by
          have heq : (fun a b => g a b && del a b) = (fun a b => ((a == u) || qX a) && (b == v)) := by
            funext a b
            by_cases hbv : b = v
            · subst hbv; simp only [del, beq_self_eq_true, Bool.and_true]
              by_cases hau : a = u
              · subst hau; simp [huv]
              · simp only [beq_false_of_ne hau, Bool.false_or]
                cases hqa : qX a
                · simp
                · simp only [qX, Bool.and_eq_true] at hqa; simp [hqa.2]
            · simp [del, beq_false_of_ne hbv]
          rw [heq, countPairs_filter_single_right A B hB v hv (fun a => (a == u) || qX a)]
          have hsp := filter_length_split A (fun a => (a == u) || qX a) (fun a => a == u)
          have hpart1 : (A.filter (fun a => ((a == u) || qX a) && !(a == u))).length = (A.filter qX).length := by
            congr 2; funext a; by_cases hau : a = u
            · subst hau; simp [hqXu]
            · simp [beq_false_of_ne hau]
          have hpart2 : (A.filter (fun a => ((a == u) || qX a) && (a == u))).length = 1 := by
            have : (fun a => ((a == u) || qX a) && (a == u)) = (fun a => a == u) := by
              funext a; by_cases hau : a = u <;> simp [hau]
            rw [this]; exact filter_length_eq_one_of_nodup A hA u hu
          omega
        have hsplit : countPairs A B g = countPairs A B g1 + countPairs A B (fun a b => g a b && del a b) := countPairs_split A B g del
        have hge : countPairs A B g1 ≤ m := by omega
        have hdiagA_le : countPairs A A (diagA B g1) ≤ countPairs A A (diagA B g) :=
          countPairs_le_of_imp A A _ _ (fun _ _ _ _ h => diagA_mono hsub1 h)
        have hdiagB_le : countPairs B B (diagB A g1) + 2 * (B.filter qY).length ≤ countPairs B B (diagB A g) := by
          apply killed_symm_pairs B hB (diagB A g1) (diagB A g) v hv qY
          · intro a _ b _ h; exact diagB_mono hsub1 h
          · exact hqYv
          · intro y _ hqy
            simp only [qY, Bool.and_eq_true] at hqy
            exact ⟨hqy.1, diagB_symm hqy.1⟩
          · intro y hy hqy
            simp only [qY, Bool.and_eq_true] at hqy
            have hkill : diagB A g1 v y = false := by
              cases h : diagB A g1 v y
              · rfl
              · exfalso
                rw [diagB_iff] at h
                rcases h with ⟨hvy, w, hw, _, _, _, hwv1, hwy1, _, _⟩
                have hwu : w ≠ u := by
                  intro heq; subst heq; simp [g1, del] at hwv1
                have hwv : g w v = true := hsub1 _ _ hwv1
                have hwy : g w y = true := hsub1 _ _ hwy1
                have hdw : diagA B g u w = true :=
                  diagA_iff.mpr ⟨hwu.symm, v, hv, y, hy, hvy, huv, hwv, hqy.2, hwy⟩
                have hqXw : qX w = true := by simp [qX, hdw, hwv]
                simp [g1, del, hqXw] at hwv1
            have hkill2 : diagB A g1 y v = false := by
              cases h : diagB A g1 y v
              · rfl
              · exfalso; have := diagB_symm h; rw [hkill] at this; cases this
            exact ⟨hkill, hkill2⟩
        rcases ih g1 hge with ⟨g', hsub', hcf', hbd'⟩
        refine ⟨g', fun a b h => hsub1 a b (hsub' a b h), hcf', by omega⟩
      · by_cases hlt2 : (B.filter qY).length < (A.filter qX).length
        · -- Case 2: |Y| < |X|. Delete (u,v) and {(u,y) : y ∈ Y}.
          let del : Nat → Nat → Bool := fun a b => (a == u) && ((b == v) || qY b)
          let g1 : Nat → Nat → Bool := fun a b => g a b && !del a b
          have hsub1 : ∀ a b, g1 a b = true → g a b = true := by
            intro a b h; simp only [g1, Bool.and_eq_true] at h; exact h.1
          have hdel_cnt : countPairs A B (fun a b => g a b && del a b) = 1 + (B.filter qY).length := by
            have heq : (fun a b => g a b && del a b) = (fun a b => (a == u) && ((b == v) || qY b)) := by
              funext a b
              by_cases hau : a = u
              · subst hau; simp only [del, beq_self_eq_true, Bool.true_and]
                by_cases hbv : b = v
                · subst hbv; simp [huv]
                · simp only [beq_false_of_ne hbv, Bool.false_or]
                  cases hqb : qY b
                  · simp
                  · simp only [qY, Bool.and_eq_true] at hqb; simp [hqb.2]
              · simp [del, beq_false_of_ne hau]
            rw [heq, countPairs_filter_single_left A B hA u hu (fun b => (b == v) || qY b)]
            have hsp := filter_length_split B (fun b => (b == v) || qY b) (fun b => b == v)
            have hpart1 : (B.filter (fun b => ((b == v) || qY b) && !(b == v))).length = (B.filter qY).length := by
              congr 2; funext b; by_cases hbv : b = v
              · subst hbv; simp [hqYv]
              · simp [beq_false_of_ne hbv]
            have hpart2 : (B.filter (fun b => ((b == v) || qY b) && (b == v))).length = 1 := by
              have : (fun b => ((b == v) || qY b) && (b == v)) = (fun b => b == v) := by
                funext b; by_cases hbv : b = v <;> simp [hbv]
              rw [this]; exact filter_length_eq_one_of_nodup B hB v hv
            omega
          have hsplit : countPairs A B g = countPairs A B g1 + countPairs A B (fun a b => g a b && del a b) := countPairs_split A B g del
          have hge : countPairs A B g1 ≤ m := by omega
          have hdiagB_le : countPairs B B (diagB A g1) ≤ countPairs B B (diagB A g) :=
            countPairs_le_of_imp B B _ _ (fun _ _ _ _ h => diagB_mono hsub1 h)
          have hdiagA_le : countPairs A A (diagA B g1) + 2 * (A.filter qX).length ≤ countPairs A A (diagA B g) := by
            apply killed_symm_pairs A hA (diagA B g1) (diagA B g) u hu qX
            · intro a _ b _ h; exact diagA_mono hsub1 h
            · exact hqXu
            · intro x _ hqx
              simp only [qX, Bool.and_eq_true] at hqx
              exact ⟨hqx.1, diagA_symm hqx.1⟩
            · intro x hx hqx
              simp only [qX, Bool.and_eq_true] at hqx
              have hkill : diagA B g1 u x = false := by
                cases h : diagA B g1 u x
                · rfl
                · exfalso
                  rw [diagA_iff] at h
                  rcases h with ⟨hux, z, hz, _, _, _, huz1, hxz1, _, _⟩
                  have hzv : z ≠ v := by
                    intro heq; subst heq; simp [g1, del] at huz1
                  have huz : g u z = true := hsub1 _ _ huz1
                  have hxz : g x z = true := hsub1 _ _ hxz1
                  have hdz : diagB A g v z = true :=
                    diagB_iff.mpr ⟨hzv.symm, u, hu, x, hx, hux, huv, huz, hqx.2, hxz⟩
                  have hqYz : qY z = true := by simp [qY, hdz, huz]
                  simp [g1, del, hqYz] at huz1
              have hkill2 : diagA B g1 x u = false := by
                cases h : diagA B g1 x u
                · rfl
                · exfalso; have := diagA_symm h; rw [hkill] at this; cases this
              exact ⟨hkill, hkill2⟩
          rcases ih g1 hge with ⟨g', hsub', hcf', hbd'⟩
          refine ⟨g', fun a b h => hsub1 a b (hsub' a b h), hcf', by omega⟩
        · -- Case 3: |X| = |Y|. Delete {(x,v) : x ∈ X} and {(u,y) : y ∈ Y}.
          have heqXY : (A.filter qX).length = (B.filter qY).length := by omega
          let del1 : Nat → Nat → Bool := fun a b => qX a && (b == v)
          let del2 : Nat → Nat → Bool := fun a b => (a == u) && qY b
          let del : Nat → Nat → Bool := fun a b => del1 a b || del2 a b
          let g1 : Nat → Nat → Bool := fun a b => g a b && !del a b
          have hsub1 : ∀ a b, g1 a b = true → g a b = true := by
            intro a b h; simp only [g1, Bool.and_eq_true] at h; exact h.1
          have hdel_cnt : countPairs A B (fun a b => g a b && del a b) =
              (A.filter qX).length + (B.filter qY).length := by
            have heq : (fun a b => g a b && del a b) = del := by
              funext a b
              cases hd : del a b
              · simp
              · simp only [Bool.and_true]
                simp only [del, del1, del2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
                rcases hd with ⟨hqa, rfl⟩ | ⟨rfl, hqb⟩
                · simp only [qX, Bool.and_eq_true] at hqa; exact hqa.2
                · simp only [qY, Bool.and_eq_true] at hqb; exact hqb.2
            rw [heq]
            have hsp := countPairs_split A B del del1
            have hpart1 : countPairs A B (fun a b => del a b && !del1 a b) = (B.filter qY).length := by
              have : (fun a b => del a b && !del1 a b) = del2 := by
                funext a b
                by_cases hau : a = u
                · subst hau; simp [del, del1, del2, hqXu]
                · simp [del, del1, del2, beq_false_of_ne hau]
              rw [this]
              exact countPairs_filter_single_left A B hA u hu qY
            have hpart2 : countPairs A B (fun a b => del a b && del1 a b) = (A.filter qX).length := by
              have : (fun a b => del a b && del1 a b) = del1 := by
                funext a b; cases h1 : del1 a b <;> cases h2 : del2 a b <;> simp [del, h1, h2]
              rw [this]
              exact countPairs_filter_single_right A B hB v hv qX
            omega
          have hsplit : countPairs A B g = countPairs A B g1 + countPairs A B (fun a b => g a b && del a b) := countPairs_split A B g del
          have hge : countPairs A B g1 ≤ m := by omega
          have hdiagB_le : countPairs B B (diagB A g1) + 2 * (B.filter qY).length ≤ countPairs B B (diagB A g) := by
            apply killed_symm_pairs B hB (diagB A g1) (diagB A g) v hv qY
            · intro a _ b _ h; exact diagB_mono hsub1 h
            · exact hqYv
            · intro y _ hqy
              simp only [qY, Bool.and_eq_true] at hqy
              exact ⟨hqy.1, diagB_symm hqy.1⟩
            · intro y hy hqy
              simp only [qY, Bool.and_eq_true] at hqy
              have hkill : diagB A g1 v y = false := by
                cases h : diagB A g1 v y
                · rfl
                · exfalso
                  rw [diagB_iff] at h
                  rcases h with ⟨hvy, w, hw, _, _, _, hwv1, hwy1, _, _⟩
                  have hwu : w ≠ u := by
                    intro heq; subst heq
                    have hqy' : qY y = true := by simp [qY, hqy.1, hqy.2]
                    simp [g1, del, del2, hqy'] at hwy1
                  have hwv : g w v = true := hsub1 _ _ hwv1
                  have hwy : g w y = true := hsub1 _ _ hwy1
                  have hdw : diagA B g u w = true :=
                    diagA_iff.mpr ⟨hwu.symm, v, hv, y, hy, hvy, huv, hwv, hqy.2, hwy⟩
                  have hqXw : qX w = true := by simp [qX, hdw, hwv]
                  simp [g1, del, del1, hqXw] at hwv1
              have hkill2 : diagB A g1 y v = false := by
                cases h : diagB A g1 y v
                · rfl
                · exfalso; have := diagB_symm h; rw [hkill] at this; cases this
              exact ⟨hkill, hkill2⟩
          have hdiagA_le : countPairs A A (diagA B g1) + 2 * (A.filter qX).length ≤ countPairs A A (diagA B g) := by
            apply killed_symm_pairs A hA (diagA B g1) (diagA B g) u hu qX
            · intro a _ b _ h; exact diagA_mono hsub1 h
            · exact hqXu
            · intro x _ hqx
              simp only [qX, Bool.and_eq_true] at hqx
              exact ⟨hqx.1, diagA_symm hqx.1⟩
            · intro x hx hqx
              simp only [qX, Bool.and_eq_true] at hqx
              have hkill : diagA B g1 u x = false := by
                cases h : diagA B g1 u x
                · rfl
                · exfalso
                  rw [diagA_iff] at h
                  rcases h with ⟨hux, z, hz, _, _, _, huz1, hxz1, _, _⟩
                  have hzv : z ≠ v := by
                    intro heq; subst heq
                    have hqx' : qX x = true := by simp [qX, hqx.1, hqx.2]
                    simp [g1, del, del1, hqx'] at hxz1
                  have huz : g u z = true := hsub1 _ _ huz1
                  have hxz : g x z = true := hsub1 _ _ hxz1
                  have hdz : diagB A g v z = true :=
                    diagB_iff.mpr ⟨hzv.symm, u, hu, x, hx, hux, huv, huz, hqx.2, hxz⟩
                  have hqYz : qY z = true := by simp [qY, hdz, huz]
                  simp [g1, del, del2, hqYz] at huz1
              have hkill2 : diagA B g1 x u = false := by
                cases h : diagA B g1 x u
                · rfl
                · exfalso; have := diagA_symm h; rw [hkill] at this; cases this
              exact ⟨hkill, hkill2⟩
          rcases ih g1 hge with ⟨g', hsub', hcf', hbd'⟩
          refine ⟨g', fun a b h => hsub1 a b (hsub' a b h), hcf', by omega⟩

/-! ## Section 4: Piece 2 — Füredi (1984) Lemma 4.4–4.5 (Family of C4-Free Bipartite Graphs) -/

structure GoodFamily (T A B : List Nat) (G : Nat → Nat → Nat → Bool) : Prop where
  c4 : ∀ i ∈ T, c4Free A B (G i)
  noMatch : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
    ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 →
      G i a1 b1 = true → G j a1 b1 = true → G i a2 b2 = true → G j a2 b2 = true → False
  noAltA : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
    ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 →
      G i a1 b1 = true → G i a2 b1 = true → G j a1 b2 = true → G j a2 b2 = true → False
  noAltB : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
    ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 →
      G i a1 b1 = true → G i a1 b2 = true → G j a2 b1 = true → G j a2 b2 = true → False

theorem GoodFamily.mono {T A B G1 G} (hGF : GoodFamily T A B G)
    (hsub : ∀ i a b, G1 i a b = true → G i a b = true) : GoodFamily T A B G1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi u hu x hx v hv y hy hux hvy h1 h2 h3 h4
    exact hGF.c4 i hi u hu x hx v hv y hy hux hvy (hsub _ _ _ h1) (hsub _ _ _ h2) (hsub _ _ _ h3) (hsub _ _ _ h4)
  · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
    exact hGF.noMatch i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb (hsub _ _ _ h1) (hsub _ _ _ h2) (hsub _ _ _ h3) (hsub _ _ _ h4)
  · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
    exact hGF.noAltA i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb (hsub _ _ _ h1) (hsub _ _ _ h2) (hsub _ _ _ h3) (hsub _ _ _ h4)
  · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
    exact hGF.noAltB i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb (hsub _ _ _ h1) (hsub _ _ _ h2) (hsub _ _ _ h3) (hsub _ _ _ h4)

def halfDiagA (T B : List Nat) (G : Nat → Nat → Nat → Bool) (a1 a2 : Nat) : Bool :=
  (a1 != a2) && T.any (fun i => B.any (fun b => G i a1 b && G i a2 b))

def halfDiagB (T A : List Nat) (G : Nat → Nat → Nat → Bool) (b1 b2 : Nat) : Bool :=
  (b1 != b2) && T.any (fun i => A.any (fun a => G i a b1 && G i a b2))

def starA (B : List Nat) (G : Nat → Nat → Nat → Bool) (a i j : Nat) : Bool :=
  (i != j) && B.any (fun b1 => G i a b1 && G j a b1 && B.any (fun b2 => (b1 != b2) && G i a b2 && G j a b2))

def starB (A : List Nat) (G : Nat → Nat → Nat → Bool) (b i j : Nat) : Bool :=
  (i != j) && A.any (fun a1 => G i a1 b && G j a1 b && A.any (fun a2 => (a1 != a2) && G i a2 b && G j a2 b))

theorem halfDiagA_iff {T B G a1 a2} :
    halfDiagA T B G a1 a2 = true ↔
      a1 ≠ a2 ∧ ∃ i ∈ T, ∃ b ∈ B, G i a1 b = true ∧ G i a2 b = true := by
  unfold halfDiagA
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]

theorem halfDiagB_iff {T A G b1 b2} :
    halfDiagB T A G b1 b2 = true ↔
      b1 ≠ b2 ∧ ∃ i ∈ T, ∃ a ∈ A, G i a b1 = true ∧ G i a b2 = true := by
  unfold halfDiagB
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]

theorem starA_iff {B G a i j} :
    starA B G a i j = true ↔
      i ≠ j ∧ ∃ b1 ∈ B, ∃ b2 ∈ B, b1 ≠ b2 ∧ G i a b1 = true ∧ G j a b1 = true ∧ G i a b2 = true ∧ G j a b2 = true := by
  unfold starA
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  constructor
  · rintro ⟨hij, b1, hb1, ⟨h1, h2⟩, b2, hb2, ⟨h12, h3⟩, h4⟩
    exact ⟨hij, b1, hb1, b2, hb2, h12, h1, h2, h3, h4⟩
  · rintro ⟨hij, b1, hb1, b2, hb2, h12, h1, h2, h3, h4⟩
    exact ⟨hij, b1, hb1, ⟨h1, h2⟩, b2, hb2, ⟨h12, h3⟩, h4⟩

theorem starB_iff {A G b i j} :
    starB A G b i j = true ↔
      i ≠ j ∧ ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ G i a1 b = true ∧ G j a1 b = true ∧ G i a2 b = true ∧ G j a2 b = true := by
  unfold starB
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  constructor
  · rintro ⟨hij, a1, ha1, ⟨h1, h2⟩, a2, ha2, ⟨h12, h3⟩, h4⟩
    exact ⟨hij, a1, ha1, a2, ha2, h12, h1, h2, h3, h4⟩
  · rintro ⟨hij, a1, ha1, a2, ha2, h12, h1, h2, h3, h4⟩
    exact ⟨hij, a1, ha1, ⟨h1, h2⟩, a2, ha2, ⟨h12, h3⟩, h4⟩

theorem starA_disj_starA {T A B G} (hGF : GoodFamily T A B G)
    {a1 a2 i j} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hne : a1 ≠ a2) (hi : i ∈ T) (hj : j ∈ T)
    (h1 : starA B G a1 i j = true) : starA B G a2 i j = false := by
  cases h2 : starA B G a2 i j
  · rfl
  · exfalso
    rw [starA_iff] at h1 h2
    rcases h1 with ⟨hij, b1, hb1, _, _, _, h11, h12, _, _⟩
    rcases h2 with ⟨_, b3, hb3, b4, hb4, hb34, h21, h22, h23, h24⟩
    by_cases h : b1 = b3
    · have hb14 : b1 ≠ b4 := h ▸ hb34
      exact hGF.noMatch i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b4 hb4 hne hb14 h11 h12 h23 h24
    · exact hGF.noMatch i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b3 hb3 hne h h11 h12 h21 h22

theorem starB_disj_starB {T A B G} (hGF : GoodFamily T A B G)
    {b1 b2 i j} (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hne : b1 ≠ b2) (hi : i ∈ T) (hj : j ∈ T)
    (h1 : starB A G b1 i j = true) : starB A G b2 i j = false := by
  cases h2 : starB A G b2 i j
  · rfl
  · exfalso
    rw [starB_iff] at h1 h2
    rcases h1 with ⟨hij, a1, ha1, _, _, _, h11, h12, _, _⟩
    rcases h2 with ⟨_, a3, ha3, a4, ha4, ha34, h21, h22, h23, h24⟩
    by_cases h : a1 = a3
    · have ha14 : a1 ≠ a4 := h ▸ ha34
      exact hGF.noMatch i hi j hj hij a1 ha1 a4 ha4 b1 hb1 b2 hb2 ha14 hne h11 h12 h23 h24
    · exact hGF.noMatch i hi j hj hij a1 ha1 a3 ha3 b1 hb1 b2 hb2 h hne h11 h12 h21 h22

theorem starA_disj_starB {T A B G} (hGF : GoodFamily T A B G)
    {a b i j} (ha : a ∈ A) (hb : b ∈ B) (hi : i ∈ T) (hj : j ∈ T)
    (h1 : starA B G a i j = true) : starB A G b i j = false := by
  cases h2 : starB A G b i j
  · rfl
  · exfalso
    rw [starA_iff] at h1
    rw [starB_iff] at h2
    rcases h1 with ⟨hij, b1, hb1, b2, hb2, hb12, h11, h12, h13, h14⟩
    rcases h2 with ⟨_, a1, ha1, a2, ha2, ha12, h21, h22, h23, h24⟩
    by_cases ha_eq : a = a1
    · have ha2ne : a ≠ a2 := ha_eq ▸ ha12
      by_cases hb_eq : b = b1
      · have hb2ne : b2 ≠ b := (hb_eq ▸ hb12).symm
        exact hGF.noMatch i hi j hj hij a ha a2 ha2 b2 hb2 b hb ha2ne hb2ne h13 h14 h23 h24
      · exact hGF.noMatch i hi j hj hij a ha a2 ha2 b1 hb1 b hb ha2ne (Ne.symm hb_eq) h11 h12 h23 h24
    · by_cases hb_eq : b = b1
      · have hb2ne : b2 ≠ b := (hb_eq ▸ hb12).symm
        exact hGF.noMatch i hi j hj hij a ha a1 ha1 b2 hb2 b hb ha_eq hb2ne h13 h14 h21 h22
      · exact hGF.noMatch i hi j hj hij a ha a1 ha1 b1 hb1 b hb ha_eq (Ne.symm hb_eq) h11 h12 h21 h22

theorem star_sum_le (T A B : List Nat) (hT : T.Nodup) (hA : A.Nodup) (hB : B.Nodup)
    (G : Nat → Nat → Nat → Bool) (hGF : GoodFamily T A B G) :
    (A.map (fun a => countPairs T T (starA B G a))).sum +
    (B.map (fun b => countPairs T T (starB A G b))).sum ≤ T.length * (T.length - 1) := by
  let qA : Nat → Nat → Bool := fun i j => A.any (fun a => starA B G a i j)
  let qB : Nat → Nat → Bool := fun i j => B.any (fun b => starB A G b i j)
  have h1 : (A.map (fun a => countPairs T T (starA B G a))).sum ≤ countPairs T T qA := by
    apply sum_countPairs_disj A T T (starA B G) qA
    · intro a1 ha1 a2 ha2 hne i hi j hj h
      exact starA_disj_starA hGF ha1 ha2 hne hi hj h
    · intro a ha i _ j _ h
      exact List.any_eq_true.mpr ⟨a, ha, h⟩
    · exact hA
  have h2 : (B.map (fun b => countPairs T T (starB A G b))).sum ≤ countPairs T T qB := by
    apply sum_countPairs_disj B T T (starB A G) qB
    · intro b1 hb1 b2 hb2 hne i hi j hj h
      exact starB_disj_starB hGF hb1 hb2 hne hi hj h
    · intro b hb i _ j _ h
      exact List.any_eq_true.mpr ⟨b, hb, h⟩
    · exact hB
  have hcomb : countPairs T T qA + countPairs T T qB ≤ countPairs T T (fun i j => i != j) := by
    apply countPairs_add_of_disj
    · intro i hi j hj hqA
      rw [List.any_eq_true] at hqA
      rcases hqA with ⟨a, ha, hsa⟩
      cases hqB : qB i j
      · rfl
      · exfalso
        rw [List.any_eq_true] at hqB
        rcases hqB with ⟨b, hb, hsb⟩
        have := starA_disj_starB hGF ha hb hi hj hsa
        rw [hsb] at this; cases this
    · intro i _ j _ h
      rcases h with hqA | hqB
      · rw [List.any_eq_true] at hqA; rcases hqA with ⟨a, _, hsa⟩
        exact bne_iff_ne.mpr (starA_iff.mp hsa).1
      · rw [List.any_eq_true] at hqB; rcases hqB with ⟨b, _, hsb⟩
        exact bne_iff_ne.mpr (starB_iff.mp hsb).1
  rw [countPairs_ne_self T hT] at hcomb
  omega

private theorem countTriples_split_edge (T A B : List Nat) (hA : A.Nodup) (hB : B.Nodup)
    (G : Nat → Nat → Nat → Bool) (a0 b0 : Nat) (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (qT : Nat → Bool) :
    countTriples T A B G =
      countTriples T A B (fun i a b => G i a b && !(qT i && (a == a0) && (b == b0))) +
      (T.filter (fun i => qT i && G i a0 b0)).length := by
  unfold countTriples
  rw [filter_length_eq_sum, ← sum_map_add]
  apply sum_map_eq
  intro i _
  have hsp := countPairs_split A B (G i) (fun a b => qT i && (a == a0) && (b == b0))
  rw [hsp]
  congr 1
  cases hqt : qT i
  · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold countPairs; simp [filter_false_length, sum_map_const]
  · simp only [Bool.true_and]
    cases hg : G i a0 b0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (fun a b => G i a b && ((a == a0) && (b == b0))) = (fun _ _ => false) := by
        funext a b
        by_cases ha : a = a0
        · by_cases hb : b = b0
          · subst ha; subst hb; simp [hg]
          · simp [beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      rw [h0]; unfold countPairs; simp [filter_false_length, sum_map_const]
    · simp only [↓reduceIte]
      have h1 : (fun a b => G i a b && ((a == a0) && (b == b0))) = (fun a b => (a == a0) && (b == b0)) := by
        funext a b
        by_cases ha : a = a0
        · by_cases hb : b = b0
          · subst ha; subst hb; simp [hg]
          · simp [beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      rw [h1, countPairs_filter_single_left A B hA a0 ha0 (fun b => b == b0)]
      exact filter_length_eq_one_of_nodup B hB b0 hb0

theorem furedi_lemma44 (T A B : List Nat) (hT : T.Nodup) (hA : A.Nodup) (hB : B.Nodup) :
    ∀ m : Nat, ∀ G : Nat → Nat → Nat → Bool,
      GoodFamily T A B G → countTriples T A B G ≤ m →
      2 * countTriples T A B G ≤
        T.length * (A.length + B.length) + T.length * (T.length - 1) +
        countPairs A A (halfDiagA T B G) + countPairs B B (halfDiagB T A G) := by
  intro m
  induction m with
  | zero =>
    intro G _ hm; omega
  | succ m ih =>
    intro G hGF hm
    by_cases hA_step : ∃ i ∈ T, ∃ a ∈ A, ∃ b ∈ B,
        G i a b = true ∧ 2 + (T.filter (fun j => starA B G a i j)).length ≤ (B.filter (fun y => G i a y)).length
    · -- Lemma 4.5 on side A: delete (a,b) from G i and all j with starA B G a i j
      rcases hA_step with ⟨i0, hi0, a0, ha0, b0, hb0, hg0, hdeg⟩
      let qT : Nat → Bool := fun j => (j == i0) || starA B G a0 i0 j
      let G1 : Nat → Nat → Nat → Bool := fun j a b => G j a b && !(qT j && (a == a0) && (b == b0))
      have hsub : ∀ j a b, G1 j a b = true → G j a b = true := by
        intro j a b h; simp only [G1, Bool.and_eq_true] at h; exact h.1
      have hGF1 : GoodFamily T A B G1 := hGF.mono hsub
      have hsplit : countTriples T A B G = countTriples T A B G1 + (T.filter (fun j => qT j && G j a0 b0)).length := countTriples_split_edge T A B hA hB G a0 b0 ha0 hb0 qT
      have hdel_pos : 1 ≤ (T.filter (fun j => qT j && G j a0 b0)).length := by
        have : (T.filter (fun j => j == i0)).length ≤ (T.filter (fun j => qT j && G j a0 b0)).length := by
          apply filter_length_le_of_imp; intro j _ hj; rw [beq_iff_eq.mp hj]; simp [qT, hg0]
        rw [filter_length_eq_one_of_nodup T hT i0 hi0] at this; exact this
      have hdel_le : (T.filter (fun j => qT j && G j a0 b0)).length ≤
          1 + (T.filter (fun j => starA B G a0 i0 j)).length := by
        have h1 : (T.filter (fun j => qT j && G j a0 b0)).length ≤ (T.filter qT).length :=
          filter_length_le_of_imp T _ _ (fun j _ h => (Bool.and_eq_true _ _ |>.mp h).1)
        have h2 := filter_length_split T qT (fun j => j == i0)
        have hp1 : (T.filter (fun j => qT j && !(j == i0))).length =
            (T.filter (fun j => starA B G a0 i0 j)).length := by
          congr 2; funext j; by_cases hj : j = i0
          · subst hj; simp [starA]
          · simp [qT, beq_false_of_ne hj]
        have hp2 : (T.filter (fun j => qT j && (j == i0))).length = 1 := by
          have : (fun j => qT j && (j == i0)) = (fun j => j == i0) := by
            funext j; by_cases hj : j = i0 <;> simp [qT, hj]
          rw [this]; exact filter_length_eq_one_of_nodup T hT i0 hi0
        omega
      have hm1 : countTriples T A B G1 ≤ m := by omega
      have hHA_le : countPairs A A (halfDiagA T B G1) ≤ countPairs A A (halfDiagA T B G) := by
        apply countPairs_le_of_imp
        intro a1 _ a2 _ h
        rw [halfDiagA_iff] at h ⊢
        rcases h with ⟨hne, j, hj, b, hb, h1, h2⟩
        exact ⟨hne, j, hj, b, hb, hsub _ _ _ h1, hsub _ _ _ h2⟩
      let qB' : Nat → Bool := fun y => (y != b0) && G i0 a0 y
      have hqB'_len : (B.filter qB').length + 1 = (B.filter (fun y => G i0 a0 y)).length := by
        have hsp := filter_length_split B (fun y => G i0 a0 y) (fun y => y == b0)
        have hp1 : (B.filter (fun y => G i0 a0 y && !(y == b0))).length = (B.filter qB').length := by
          congr 2; funext y; simp [qB', bne, Bool.and_comm]
        have hp2 : (B.filter (fun y => G i0 a0 y && (y == b0))).length = 1 := by
          have : (fun y => G i0 a0 y && (y == b0)) = (fun y => y == b0) := by
            funext y; by_cases hy : y = b0
            · subst hy; simp [hg0]
            · simp [beq_false_of_ne hy]
          rw [this]; exact filter_length_eq_one_of_nodup B hB b0 hb0
        omega
      have hHB_le : countPairs B B (halfDiagB T A G1) + 2 * (B.filter qB').length ≤ countPairs B B (halfDiagB T A G) := by
        apply killed_symm_pairs B hB (halfDiagB T A G1) (halfDiagB T A G) b0 hb0 qB'
        · intro b1 _ b2 _ h
          rw [halfDiagB_iff] at h ⊢
          rcases h with ⟨hne, j, hj, a, ha, h1, h2⟩
          exact ⟨hne, j, hj, a, ha, hsub _ _ _ h1, hsub _ _ _ h2⟩
        · simp [qB']
        · intro y _ hqy
          simp only [qB', Bool.and_eq_true, bne_iff_ne] at hqy
          exact ⟨halfDiagB_iff.mpr ⟨hqy.1.symm, i0, hi0, a0, ha0, hg0, hqy.2⟩,
                 halfDiagB_iff.mpr ⟨hqy.1, i0, hi0, a0, ha0, hqy.2, hg0⟩⟩
        · intro y hy hqy
          simp only [qB', Bool.and_eq_true, bne_iff_ne] at hqy
          have hkill : halfDiagB T A G1 b0 y = false := by
            cases h : halfDiagB T A G1 b0 y
            · rfl
            · exfalso
              rw [halfDiagB_iff] at h
              rcases h with ⟨_, k, hk, a', ha', hk1, hk2⟩
              have hk1' := hsub _ _ _ hk1
              have hk2' := hsub _ _ _ hk2
              by_cases ha_eq : a' = a0
              · subst a'
                by_cases hk_eq : k = i0
                · subst k; simp [G1, qT] at hk1
                · have hst : starA B G a0 i0 k = true :=
                    starA_iff.mpr ⟨Ne.symm hk_eq, b0, hb0, y, hy, hqy.1.symm, hg0, hk1', hqy.2, hk2'⟩
                  simp [G1, qT, hst] at hk1
              · by_cases hk_eq : k = i0
                · subst k
                  exact hGF.c4 i0 hi0 a0 ha0 a' ha' b0 hb0 y hy (Ne.symm ha_eq) hqy.1.symm hg0 hk1' hk2' hqy.2
                · exact hGF.noAltB i0 hi0 k hk (Ne.symm hk_eq) a0 ha0 a' ha' b0 hb0 y hy (Ne.symm ha_eq) hqy.1.symm hg0 hqy.2 hk1' hk2'
          have hkill2 : halfDiagB T A G1 y b0 = false := by
            cases h : halfDiagB T A G1 y b0
            · rfl
            · exfalso
              rw [halfDiagB_iff] at h
              rcases h with ⟨hne, k, hk, a', ha', hk1, hk2⟩
              have : halfDiagB T A G1 b0 y = true :=
                halfDiagB_iff.mpr ⟨hne.symm, k, hk, a', ha', hk2, hk1⟩
              rw [hkill] at this; cases this
          exact ⟨hkill, hkill2⟩
      have hih := ih G1 hGF1 hm1
      omega
    · by_cases hB_step : ∃ i ∈ T, ∃ a ∈ A, ∃ b ∈ B,
          G i a b = true ∧ 2 + (T.filter (fun j => starB A G b i j)).length ≤ (A.filter (fun x => G i x b)).length
      · -- Lemma 4.5 on side B: delete (a,b) from G i and all j with starB A G b i j
        rcases hB_step with ⟨i0, hi0, a0, ha0, b0, hb0, hg0, hdeg⟩
        let qT : Nat → Bool := fun j => (j == i0) || starB A G b0 i0 j
        let G1 : Nat → Nat → Nat → Bool := fun j a b => G j a b && !(qT j && (a == a0) && (b == b0))
        have hsub : ∀ j a b, G1 j a b = true → G j a b = true := by
          intro j a b h; simp only [G1, Bool.and_eq_true] at h; exact h.1
        have hGF1 : GoodFamily T A B G1 := hGF.mono hsub
        have hsplit : countTriples T A B G = countTriples T A B G1 + (T.filter (fun j => qT j && G j a0 b0)).length := countTriples_split_edge T A B hA hB G a0 b0 ha0 hb0 qT
        have hdel_pos : 1 ≤ (T.filter (fun j => qT j && G j a0 b0)).length := by
          have : (T.filter (fun j => j == i0)).length ≤ (T.filter (fun j => qT j && G j a0 b0)).length := by
            apply filter_length_le_of_imp; intro j _ hj; rw [beq_iff_eq.mp hj]; simp [qT, hg0]
          rw [filter_length_eq_one_of_nodup T hT i0 hi0] at this; exact this
        have hdel_le : (T.filter (fun j => qT j && G j a0 b0)).length ≤
            1 + (T.filter (fun j => starB A G b0 i0 j)).length := by
          have h1 : (T.filter (fun j => qT j && G j a0 b0)).length ≤ (T.filter qT).length :=
            filter_length_le_of_imp T _ _ (fun j _ h => (Bool.and_eq_true _ _ |>.mp h).1)
          have h2 := filter_length_split T qT (fun j => j == i0)
          have hp1 : (T.filter (fun j => qT j && !(j == i0))).length =
              (T.filter (fun j => starB A G b0 i0 j)).length := by
            congr 2; funext j; by_cases hj : j = i0
            · subst hj; simp [starB]
            · simp [qT, beq_false_of_ne hj]
          have hp2 : (T.filter (fun j => qT j && (j == i0))).length = 1 := by
            have : (fun j => qT j && (j == i0)) = (fun j => j == i0) := by
              funext j; by_cases hj : j = i0 <;> simp [qT, hj]
            rw [this]; exact filter_length_eq_one_of_nodup T hT i0 hi0
          omega
        have hm1 : countTriples T A B G1 ≤ m := by omega
        have hHB_le : countPairs B B (halfDiagB T A G1) ≤ countPairs B B (halfDiagB T A G) := by
          apply countPairs_le_of_imp
          intro b1 _ b2 _ h
          rw [halfDiagB_iff] at h ⊢
          rcases h with ⟨hne, j, hj, a, ha, h1, h2⟩
          exact ⟨hne, j, hj, a, ha, hsub _ _ _ h1, hsub _ _ _ h2⟩
        let qA' : Nat → Bool := fun x => (x != a0) && G i0 x b0
        have hqA'_len : (A.filter qA').length + 1 = (A.filter (fun x => G i0 x b0)).length := by
          have hsp := filter_length_split A (fun x => G i0 x b0) (fun x => x == a0)
          have hp1 : (A.filter (fun x => G i0 x b0 && !(x == a0))).length = (A.filter qA').length := by
            congr 2; funext x; simp [qA', bne, Bool.and_comm]
          have hp2 : (A.filter (fun x => G i0 x b0 && (x == a0))).length = 1 := by
            have : (fun x => G i0 x b0 && (x == a0)) = (fun x => x == a0) := by
              funext x; by_cases hx : x = a0
              · subst hx; simp [hg0]
              · simp [beq_false_of_ne hx]
            rw [this]; exact filter_length_eq_one_of_nodup A hA a0 ha0
          omega
        have hHA_le : countPairs A A (halfDiagA T B G1) + 2 * (A.filter qA').length ≤ countPairs A A (halfDiagA T B G) := by
          apply killed_symm_pairs A hA (halfDiagA T B G1) (halfDiagA T B G) a0 ha0 qA'
          · intro a1 _ a2 _ h
            rw [halfDiagA_iff] at h ⊢
            rcases h with ⟨hne, j, hj, b, hb, h1, h2⟩
            exact ⟨hne, j, hj, b, hb, hsub _ _ _ h1, hsub _ _ _ h2⟩
          · simp [qA']
          · intro x _ hqx
            simp only [qA', Bool.and_eq_true, bne_iff_ne] at hqx
            exact ⟨halfDiagA_iff.mpr ⟨hqx.1.symm, i0, hi0, b0, hb0, hg0, hqx.2⟩,
                   halfDiagA_iff.mpr ⟨hqx.1, i0, hi0, b0, hb0, hqx.2, hg0⟩⟩
          · intro x hx hqx
            simp only [qA', Bool.and_eq_true, bne_iff_ne] at hqx
            have hkill : halfDiagA T B G1 a0 x = false := by
              cases h : halfDiagA T B G1 a0 x
              · rfl
              · exfalso
                rw [halfDiagA_iff] at h
                rcases h with ⟨_, k, hk, b', hb', hk1, hk2⟩
                have hk1' := hsub _ _ _ hk1
                have hk2' := hsub _ _ _ hk2
                by_cases hb_eq : b' = b0
                · subst b'
                  by_cases hk_eq : k = i0
                  · subst k; simp [G1, qT] at hk1
                  · have hst : starB A G b0 i0 k = true :=
                      starB_iff.mpr ⟨Ne.symm hk_eq, a0, ha0, x, hx, hqx.1.symm, hg0, hk1', hqx.2, hk2'⟩
                    simp [G1, qT, hst] at hk1
                · by_cases hk_eq : k = i0
                  · subst k
                    exact hGF.c4 i0 hi0 a0 ha0 x hx b0 hb0 b' hb' hqx.1.symm (Ne.symm hb_eq) hg0 hqx.2 hk2' hk1'
                  · exact hGF.noAltA i0 hi0 k hk (Ne.symm hk_eq) a0 ha0 x hx b0 hb0 b' hb' hqx.1.symm (Ne.symm hb_eq) hg0 hqx.2 hk1' hk2'
            have hkill2 : halfDiagA T B G1 x a0 = false := by
              cases h : halfDiagA T B G1 x a0
              · rfl
              · exfalso
                rw [halfDiagA_iff] at h
                rcases h with ⟨hne, k, hk, b', hb', hk1, hk2⟩
                have : halfDiagA T B G1 a0 x = true :=
                  halfDiagA_iff.mpr ⟨hne.symm, k, hk, b', hb', hk2, hk1⟩
                rw [hkill] at this; cases this
            exact ⟨hkill, hkill2⟩
        have hih := ih G1 hGF1 hm1
        omega
      · -- Base case (4.6): every vertex degree ≤ 1 + star-degree
        have hdegA : ∀ i ∈ T, ∀ a ∈ A,
            (B.filter (fun y => G i a y)).length ≤ 1 + (T.filter (fun j => starA B G a i j)).length := by
          intro i hi a ha
          cases hlen : (B.filter (fun y => G i a y)).length with
          | zero => omega
          | succ k =>
            have hne : B.filter (fun y => G i a y) ≠ [] := by
              intro h; rw [h] at hlen; simp at hlen
            rcases List.exists_mem_of_ne_nil _ hne with ⟨b, hb⟩
            rw [List.mem_filter] at hb
            have hnot : ¬ (2 + (T.filter (fun j => starA B G a i j)).length ≤ (B.filter (fun y => G i a y)).length) :=
              fun h => hA_step ⟨i, hi, a, ha, b, hb.1, hb.2, h⟩
            omega
        have hdegB : ∀ i ∈ T, ∀ b ∈ B,
            (A.filter (fun x => G i x b)).length ≤ 1 + (T.filter (fun j => starB A G b i j)).length := by
          intro i hi b hb
          cases hlen : (A.filter (fun x => G i x b)).length with
          | zero => omega
          | succ k =>
            have hne : A.filter (fun x => G i x b) ≠ [] := by
              intro h; rw [h] at hlen; simp at hlen
            rcases List.exists_mem_of_ne_nil _ hne with ⟨a, ha⟩
            rw [List.mem_filter] at ha
            have hnot : ¬ (2 + (T.filter (fun j => starB A G b i j)).length ≤ (A.filter (fun x => G i x b)).length) :=
              fun h => hB_step ⟨i, hi, a, ha.1, b, hb, ha.2, h⟩
            omega
        have hsumA : countTriples T A B G ≤
            T.length * A.length + (A.map (fun a => countPairs T T (starA B G a))).sum := by
          unfold countTriples countPairs
          rw [sum_map_swap T A]
          have h1 : (A.map (fun a => (T.map (fun i => (B.filter (fun y => G i a y)).length)).sum)).sum ≤
              (A.map (fun a => (T.map (fun i => 1 + (T.filter (fun j => starA B G a i j)).length)).sum)).sum := by
            apply sum_map_le; intro a ha; apply sum_map_le; intro i hi; exact hdegA i hi a ha
          have h2 : (A.map (fun a => (T.map (fun i => 1 + (T.filter (fun j => starA B G a i j)).length)).sum)).sum =
              T.length * A.length + (A.map (fun a => (T.map (fun i => (T.filter (fun j => starA B G a i j)).length)).sum)).sum := by
            have hstep : ∀ a ∈ A,
                (T.map (fun i => 1 + (T.filter (fun j => starA B G a i j)).length)).sum =
                T.length + (T.map (fun i => (T.filter (fun j => starA B G a i j)).length)).sum := by
              intro a _; rw [sum_map_add, sum_map_const]; omega
            rw [sum_map_eq _ _ A hstep, sum_map_add, sum_map_const, Nat.mul_comm]
          exact Nat.le_trans h1 (Nat.le_of_eq h2)
        have hsumB : countTriples T A B G ≤
            T.length * B.length + (B.map (fun b => countPairs T T (starB A G b))).sum := by
          have hsw : countTriples T A B G =
              (T.map (fun i => countPairs B A (fun b a => G i a b))).sum := by
            unfold countTriples; apply sum_map_eq; intro i _; exact countPairs_swap A B (G i)
          rw [hsw]; unfold countPairs
          rw [sum_map_swap T B]
          have h1 : (B.map (fun b => (T.map (fun i => (A.filter (fun x => G i x b)).length)).sum)).sum ≤
              (B.map (fun b => (T.map (fun i => 1 + (T.filter (fun j => starB A G b i j)).length)).sum)).sum := by
            apply sum_map_le; intro b hb; apply sum_map_le; intro i hi; exact hdegB i hi b hb
          have h2 : (B.map (fun b => (T.map (fun i => 1 + (T.filter (fun j => starB A G b i j)).length)).sum)).sum =
              T.length * B.length + (B.map (fun b => (T.map (fun i => (T.filter (fun j => starB A G b i j)).length)).sum)).sum := by
            have hstep : ∀ b ∈ B,
                (T.map (fun i => 1 + (T.filter (fun j => starB A G b i j)).length)).sum =
                T.length + (T.map (fun i => (T.filter (fun j => starB A G b i j)).length)).sum := by
              intro b _; rw [sum_map_add, sum_map_const]; omega
            rw [sum_map_eq _ _ B hstep, sum_map_add, sum_map_const, Nat.mul_comm]
          exact Nat.le_trans h1 (Nat.le_of_eq h2)
        have hst := star_sum_le T A B hT hA hB G hGF
        have hmul : T.length * (A.length + B.length) = T.length * A.length + T.length * B.length :=
          Nat.mul_add _ _ _
        omega

/-! ## Section 5: Piece 3 — Exact 3-Partite Füredi Bound -/

private theorem e643_disj6 (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    {t1 t2 a1 a2 b1 b2 : Nat}
    (ht : t1 ≠ t2) (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (hta1 : t1 ≠ a1) (hta2 : t1 ≠ a2) (htb1 : t1 ≠ b1) (htb2 : t1 ≠ b2)
    (ht2a1 : t2 ≠ a1) (ht2a2 : t2 ≠ a2) (ht2b1 : t2 ≠ b1) (ht2b2 : t2 ≠ b2)
    (hab1 : a1 ≠ b1) (hab2 : a1 ≠ b2) (ha2b1 : a2 ≠ b1) (ha2b2 : a2 ≠ b2)
    (h1 : inF t1 a1 b1 = true) (h2 : inF t2 a2 b2 = true)
    (h3 : inF t1 a2 b2 = true) (h4 : inF t2 a1 b1 = true) : False := by
  have hd12 : ∀ x, ¬ (mem3 x t1 a1 b1 ∧ mem3 x t2 a2 b2) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta2 h
    · exact htb2 h
    · exact ht2a1 h.symm
    · exact ha h
    · exact hab2 h
    · exact ht2b1 h.symm
    · exact ha2b1 h.symm
    · exact hb h
  have hd34 : ∀ x, ¬ (mem3 x t1 a2 b2 ∧ mem3 x t2 a1 b1) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta1 h
    · exact htb1 h
    · exact ht2a2 h.symm
    · exact ha h.symm
    · exact ha2b1 h
    · exact ht2b2 h.symm
    · exact hab2 h.symm
    · exact hb h.symm
  have hunion : ∀ x, (mem3 x t1 a1 b1 ∨ mem3 x t2 a2 b2) ↔ (mem3 x t1 a2 b2 ∨ mem3 x t2 a1 b1) := by
    intro x; simp only [mem3]; constructor <;> (intro h; rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp)
  rcases hF t1 a1 b1 t2 a2 b2 t1 a2 b2 t2 a1 b1 h1 h2 h3 h4 hd12 hd34 hunion with heq | heq
  · have := (heq a1).mp (Or.inr (Or.inl rfl))
    rcases this with h | h | h
    · exact hta1 h.symm
    · exact ha h
    · exact hab2 h
  · have := (heq t1).mp (Or.inl rfl)
    rcases this with h | h | h
    · exact ht h
    · exact hta1 h
    · exact htb1 h

private theorem e643_altA (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    {t1 t2 a1 a2 b1 b2 : Nat}
    (ht : t1 ≠ t2) (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (hta1 : t1 ≠ a1) (hta2 : t1 ≠ a2) (htb1 : t1 ≠ b1) (htb2 : t1 ≠ b2)
    (ht2a1 : t2 ≠ a1) (ht2a2 : t2 ≠ a2) (ht2b1 : t2 ≠ b1) (ht2b2 : t2 ≠ b2)
    (hab1 : a1 ≠ b1) (hab2 : a1 ≠ b2) (ha2b1 : a2 ≠ b1) (ha2b2 : a2 ≠ b2)
    (h1 : inF t1 a1 b1 = true) (h2 : inF t1 a2 b1 = true)
    (h3 : inF t2 a1 b2 = true) (h4 : inF t2 a2 b2 = true) : False := by
  have hd12 : ∀ x, ¬ (mem3 x t1 a1 b1 ∧ mem3 x t2 a2 b2) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta2 h
    · exact htb2 h
    · exact ht2a1 h.symm
    · exact ha h
    · exact hab2 h
    · exact ht2b1 h.symm
    · exact ha2b1 h.symm
    · exact hb h
  have hd34 : ∀ x, ¬ (mem3 x t1 a2 b1 ∧ mem3 x t2 a1 b2) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta1 h
    · exact htb2 h
    · exact ht2a2 h.symm
    · exact ha h.symm
    · exact ha2b2 h
    · exact ht2b1 h.symm
    · exact hab1 h.symm
    · exact hb h
  have hunion : ∀ x, (mem3 x t1 a1 b1 ∨ mem3 x t2 a2 b2) ↔ (mem3 x t1 a2 b1 ∨ mem3 x t2 a1 b2) := by
    intro x; simp only [mem3]; constructor <;> (intro h; rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp)
  rcases hF t1 a1 b1 t2 a2 b2 t1 a2 b1 t2 a1 b2 h1 h4 h2 h3 hd12 hd34 hunion with heq | heq
  · have := (heq a1).mp (Or.inr (Or.inl rfl))
    rcases this with h | h | h
    · exact hta1 h.symm
    · exact ha h
    · exact hab1 h
  · have := (heq t1).mp (Or.inl rfl)
    rcases this with h | h | h
    · exact ht h
    · exact hta1 h
    · exact htb2 h

private theorem e643_altB (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    {t1 t2 a1 a2 b1 b2 : Nat}
    (ht : t1 ≠ t2) (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (hta1 : t1 ≠ a1) (hta2 : t1 ≠ a2) (htb1 : t1 ≠ b1) (htb2 : t1 ≠ b2)
    (ht2a1 : t2 ≠ a1) (ht2a2 : t2 ≠ a2) (ht2b1 : t2 ≠ b1) (ht2b2 : t2 ≠ b2)
    (hab1 : a1 ≠ b1) (hab2 : a1 ≠ b2) (ha2b1 : a2 ≠ b1) (ha2b2 : a2 ≠ b2)
    (h1 : inF t1 a1 b1 = true) (h2 : inF t1 a1 b2 = true)
    (h3 : inF t2 a2 b1 = true) (h4 : inF t2 a2 b2 = true) : False := by
  have hd12 : ∀ x, ¬ (mem3 x t1 a1 b1 ∧ mem3 x t2 a2 b2) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta2 h
    · exact htb2 h
    · exact ht2a1 h.symm
    · exact ha h
    · exact hab2 h
    · exact ht2b1 h.symm
    · exact ha2b1 h.symm
    · exact hb h
  have hd34 : ∀ x, ¬ (mem3 x t1 a1 b2 ∧ mem3 x t2 a2 b1) := by
    intro x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact ht h
    · exact hta2 h
    · exact htb1 h
    · exact ht2a1 h.symm
    · exact ha h
    · exact hab1 h
    · exact ht2b2 h.symm
    · exact ha2b2 h.symm
    · exact hb h.symm
  have hunion : ∀ x, (mem3 x t1 a1 b1 ∨ mem3 x t2 a2 b2) ↔ (mem3 x t1 a1 b2 ∨ mem3 x t2 a2 b1) := by
    intro x; simp only [mem3]; constructor <;> (intro h; rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp)
  rcases hF t1 a1 b1 t2 a2 b2 t1 a1 b2 t2 a2 b1 h1 h4 h2 h3 hd12 hd34 hunion with heq | heq
  · have := (heq b1).mp (Or.inr (Or.inr rfl))
    rcases this with h | h | h
    · exact htb1 h.symm
    · exact hab1 h.symm
    · exact hb h
  · have := (heq t1).mp (Or.inl rfl)
    rcases this with h | h | h
    · exact ht h
    · exact hta2 h
    · exact htb1 h

theorem furedi_3partite (inF : Nat → Nat → Nat → Bool) (hF : E643Free inF)
    (T A B : List Nat) (hT : T.Nodup) (hA : A.Nodup) (hB : B.Nodup)
    (hTA : ∀ x, x ∈ T → x ∉ A) (hTB : ∀ x, x ∈ T → x ∉ B) (hAB : ∀ x, x ∈ A → x ∉ B) :
    2 * countTriples T A B inF ≤
      T.length * (A.length + B.length) + T.length * (T.length - 1) +
      2 * (A.length * (A.length - 1)) + 2 * (B.length * (B.length - 1)) := by
  -- Step 1: For each i, pick a C4-free subgraph G' i ⊆ inF i
  have hpick : ∀ i : Nat, ∃ g' : Nat → Nat → Bool,
      (∀ a b, g' a b = true → inF i a b = true) ∧
      c4Free A B g' ∧
      2 * countPairs A B (inF i) ≤ 2 * countPairs A B g' + countPairs A A (diagA B (inF i)) + countPairs B B (diagB A (inF i)) := by
    intro i
    exact bipartite_c4_free_subgraph A B hA hB (countPairs A B (inF i)) (inF i) (Nat.le_refl _)
  let G' : Nat → Nat → Nat → Bool := fun i => Classical.choose (hpick i)
  have hG'_sub : ∀ i a b, G' i a b = true → inF i a b = true :=
    fun i => (Classical.choose_spec (hpick i)).1
  have hG'_c4 : ∀ i, c4Free A B (G' i) :=
    fun i => (Classical.choose_spec (hpick i)).2.1
  have hG'_bd : ∀ i, 2 * countPairs A B (inF i) ≤
      2 * countPairs A B (G' i) + countPairs A A (diagA B (inF i)) + countPairs B B (diagB A (inF i)) :=
    fun i => (Classical.choose_spec (hpick i)).2.2
  -- Step 2: GoodFamily T A B G'
  have hGF : GoodFamily T A B G' := by
    refine ⟨fun i _ => hG'_c4 i, ?_, ?_, ?_⟩
    · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
      exact e643_disj6 inF hF hij ha hb
        (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha2))
        (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb2))
        (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha2))
        (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb2))
        (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb2))
        (fun h => hAB a2 ha2 (h ▸ hb1)) (fun h => hAB a2 ha2 (h ▸ hb2))
        (hG'_sub _ _ _ h1) (hG'_sub _ _ _ h4) (hG'_sub _ _ _ h3) (hG'_sub _ _ _ h2)
    · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
      exact e643_altA inF hF hij ha hb
        (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha2))
        (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb2))
        (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha2))
        (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb2))
        (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb2))
        (fun h => hAB a2 ha2 (h ▸ hb1)) (fun h => hAB a2 ha2 (h ▸ hb2))
        (hG'_sub _ _ _ h1) (hG'_sub _ _ _ h2) (hG'_sub _ _ _ h3) (hG'_sub _ _ _ h4)
    · intro i hi j hj hij a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha hb h1 h2 h3 h4
      exact e643_altB inF hF hij ha hb
        (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha2))
        (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb2))
        (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha2))
        (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb2))
        (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb2))
        (fun h => hAB a2 ha2 (h ▸ hb1)) (fun h => hAB a2 ha2 (h ▸ hb2))
        (hG'_sub _ _ _ h1) (hG'_sub _ _ _ h2) (hG'_sub _ _ _ h3) (hG'_sub _ _ _ h4)
  -- Wait: check last call! In noAltB: h1: G i a1 b1, h2: G i a1 b2, h3: G j a2 b1, h4: G j a2 b2.
  -- In e643_altA: needs inF t1 a1 b1, inF t1 a2 b1, inF t2 a1 b2, inF t2 a2 b2 — NOT matching!
  -- Let's verify in Lean right after writing or fix directly:
  -- For noAltB: A={i, a1, b1}, B={j, a2, b2}, C={i, a1, b2}, D={j, a2, b1}!
  -- Step 3: Disjointness of diagA and diagB across i ∈ T
  have hdiagA_sum : (T.map (fun i => countPairs A A (diagA B (inF i)))).sum ≤ A.length * (A.length - 1) := by
    rw [← countPairs_ne_self A hA]
    apply sum_countPairs_disj T A A (fun i => diagA B (inF i)) (fun a1 a2 => a1 != a2)
    · intro i hi j hj hij a1 ha1 a2 ha2 hd1
      cases hd2 : diagA B (inF j) a1 a2
      · rfl
      · exfalso
        rw [diagA_iff] at hd1 hd2
        rcases hd1 with ⟨ha, b1, hb1, _, _, _, h11, h12, _, _⟩
        rcases hd2 with ⟨_, b3, hb3, b4, hb4, hb34, h21, h22, h23, h24⟩
        by_cases h : b1 = b3
        · exact e643_altA inF hF hij ha (h ▸ hb34)
            (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha2))
            (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb4))
            (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha2))
            (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb4))
            (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb4))
            (fun h => hAB a2 ha2 (h ▸ hb1)) (fun h => hAB a2 ha2 (h ▸ hb4))
            h11 h12 h23 h24
        · exact e643_altA inF hF hij ha h
            (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha2))
            (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb3))
            (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha2))
            (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb3))
            (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb3))
            (fun h => hAB a2 ha2 (h ▸ hb1)) (fun h => hAB a2 ha2 (h ▸ hb3))
            h11 h12 h21 h22
    · intro i _ a1 _ a2 _ hd; exact bne_iff_ne.mpr (diagA_iff.mp hd).1
    · exact hT
  have hdiagB_sum : (T.map (fun i => countPairs B B (diagB A (inF i)))).sum ≤ B.length * (B.length - 1) := by
    rw [← countPairs_ne_self B hB]
    apply sum_countPairs_disj T B B (fun i => diagB A (inF i)) (fun b1 b2 => b1 != b2)
    · intro i hi j hj hij b1 hb1 b2 hb2 hd1
      cases hd2 : diagB A (inF j) b1 b2
      · rfl
      · exfalso
        rw [diagB_iff] at hd1 hd2
        rcases hd1 with ⟨hb, a1, ha1, _, _, _, h11, h12, _, _⟩
        rcases hd2 with ⟨_, a3, ha3, a4, ha4, ha34, h21, h22, h23, h24⟩
        by_cases h : a1 = a3
        · -- Need e643_altB
          have ha : a1 ≠ a4 := h ▸ ha34
          exact e643_altB inF hF hij ha hb
            (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha4))
            (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb2))
            (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha4))
            (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb2))
            (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb2))
            (fun h => hAB a4 ha4 (h ▸ hb1)) (fun h => hAB a4 ha4 (h ▸ hb2))
            h11 h12 h23 h24
        · exact e643_altB inF hF hij h hb
            (fun h => hTA i hi (h ▸ ha1)) (fun h => hTA i hi (h ▸ ha3))
            (fun h => hTB i hi (h ▸ hb1)) (fun h => hTB i hi (h ▸ hb2))
            (fun h => hTA j hj (h ▸ ha1)) (fun h => hTA j hj (h ▸ ha3))
            (fun h => hTB j hj (h ▸ hb1)) (fun h => hTB j hj (h ▸ hb2))
            (fun h => hAB a1 ha1 (h ▸ hb1)) (fun h => hAB a1 ha1 (h ▸ hb2))
            (fun h => hAB a3 ha3 (h ▸ hb1)) (fun h => hAB a3 ha3 (h ▸ hb2))
            h11 h12 h21 h22
    · intro i _ b1 _ b2 _ hd; exact bne_iff_ne.mpr (diagB_iff.mp hd).1
    · exact hT
  have hsum_step : 2 * countTriples T A B inF ≤
      2 * countTriples T A B G' +
      (T.map (fun i => countPairs A A (diagA B (inF i)))).sum +
      (T.map (fun i => countPairs B B (diagB A (inF i)))).sum := by
    unfold countTriples
    rw [← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_add, ← sum_map_add]
    apply sum_map_le
    intro i _; exact hG'_bd i
  have hl44 := furedi_lemma44 T A B hT hA hB (countTriples T A B G') G' hGF (Nat.le_refl _)
  have hHA_triv : countPairs A A (halfDiagA T B G') ≤ A.length * (A.length - 1) :=
    countPairs_le_ne_self A hA _ (fun a _ => by simp [halfDiagA])
  have hHB_triv : countPairs B B (halfDiagB T A G') ≤ B.length * (B.length - 1) :=
    countPairs_le_ne_self B hB _ (fun b _ => by simp [halfDiagB])
  omega

/-! ## Section 6: Piece 4 — Exact 3-Coloring Averaging (Zero Factorials) -/

def colorings : List Nat → List (List Nat × List Nat × List Nat)
  | [] => [([], [], [])]
  | x :: rest =>
      (colorings rest).map (fun c => (x :: c.1, c.2.1, c.2.2)) ++
      (colorings rest).map (fun c => (c.1, x :: c.2.1, c.2.2)) ++
      (colorings rest).map (fun c => (c.1, c.2.1, x :: c.2.2))

theorem colorings_length (H : List Nat) : (colorings H).length = 3 ^ H.length := by
  induction H with
  | nil => simp [colorings]
  | cons x rest ih =>
    simp only [colorings, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem colorings_valid (H : List Nat) (hH : H.Nodup) :
    ∀ c ∈ colorings H,
      c.1.Nodup ∧ c.2.1.Nodup ∧ c.2.2.Nodup ∧
      (∀ z ∈ c.1, z ∈ H) ∧ (∀ z ∈ c.2.1, z ∈ H) ∧ (∀ z ∈ c.2.2, z ∈ H) ∧
      (∀ z, z ∈ c.1 → z ∉ c.2.1) ∧ (∀ z, z ∈ c.1 → z ∉ c.2.2) ∧ (∀ z, z ∈ c.2.1 → z ∉ c.2.2) := by
  induction H with
  | nil =>
    intro c hc
    simp only [colorings, List.mem_singleton] at hc
    subst hc
    refine ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | cons x rest ih =>
    have hnd := List.nodup_cons.mp hH
    intro c hc
    simp only [colorings, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩) | ⟨c0, hc0, rfl⟩
    · rcases ih hnd.2 c0 hc0 with ⟨n1, n2, n3, m1, m2, m3, d12, d13, d23⟩
      refine ⟨List.nodup_cons.mpr ⟨fun h => hnd.1 (m1 x h), n1⟩, n2, n3, ?_, ?_, ?_, ?_, ?_, d23⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (m1 z hz')
      · intro z hz; exact List.mem_cons_of_mem _ (m2 z hz)
      · intro z hz; exact List.mem_cons_of_mem _ (m3 z hz)
      · intro z hz h2; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hnd.1 (m2 z h2)
        · exact d12 z hz' h2
      · intro z hz h3; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hnd.1 (m3 z h3)
        · exact d13 z hz' h3
    · rcases ih hnd.2 c0 hc0 with ⟨n1, n2, n3, m1, m2, m3, d12, d13, d23⟩
      refine ⟨n1, List.nodup_cons.mpr ⟨fun h => hnd.1 (m2 x h), n2⟩, n3, ?_, ?_, ?_, ?_, d13, ?_⟩
      · intro z hz; exact List.mem_cons_of_mem _ (m1 z hz)
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (m2 z hz')
      · intro z hz; exact List.mem_cons_of_mem _ (m3 z hz)
      · intro z hz h2; rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hnd.1 (m1 z hz)
        · exact d12 z hz h2'
      · intro z hz h3; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hnd.1 (m3 z h3)
        · exact d23 z hz' h3
    · rcases ih hnd.2 c0 hc0 with ⟨n1, n2, n3, m1, m2, m3, d12, d13, d23⟩
      refine ⟨n1, n2, List.nodup_cons.mpr ⟨fun h => hnd.1 (m3 x h), n3⟩, ?_, ?_, ?_, d12, ?_, ?_⟩
      · intro z hz; exact List.mem_cons_of_mem _ (m1 z hz)
      · intro z hz; exact List.mem_cons_of_mem _ (m2 z hz)
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (m3 z hz')
      · intro z hz h3; rcases List.mem_cons.mp h3 with rfl | h3'
        · exact hnd.1 (m1 z hz)
        · exact d13 z hz h3'
      · intro z hz h3; rcases List.mem_cons.mp h3 with rfl | h3'
        · exact hnd.1 (m2 z hz)
        · exact d23 z hz h3'

private theorem sum_colorings_single (H : List Nat) (hH : H.Nodup) (x : Nat) (hx : x ∈ H) :
    ((colorings H).map (fun c => if x ∈ c.1 then 1 else 0)).sum = 3 ^ (H.length - 1) ∧
    ((colorings H).map (fun c => if x ∈ c.2.1 then 1 else 0)).sum = 3 ^ (H.length - 1) ∧
    ((colorings H).map (fun c => if x ∈ c.2.2 then 1 else 0)).sum = 3 ^ (H.length - 1) := by
  induction H with
  | nil => cases hx
  | cons y rest ih =>
    have hnd := List.nodup_cons.mp hH
    have hval := colorings_valid rest hnd.2
    simp only [colorings, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h0 : ∀ c ∈ colorings rest, x ∉ c.1 ∧ x ∉ c.2.1 ∧ x ∉ c.2.2 := by
        intro c hc
        rcases hval c hc with ⟨_, _, _, m1, m2, m3, _, _, _⟩
        exact ⟨fun h => hnd.1 (m1 x h), fun h => hnd.1 (m2 x h), fun h => hnd.1 (m3 x h)⟩
      have s1 : ((colorings rest).map (fun c => if x ∈ x :: c.1 then 1 else 0)).sum = 3 ^ rest.length := by
        rw [sum_map_eq _ (fun _ => 1) _ (fun c _ => by simp), sum_map_const, colorings_length]; omega
      have s2 : ((colorings rest).map (fun c => if x ∈ c.1 then 1 else 0)).sum = 0 := by
        rw [sum_map_eq _ (fun _ => 0) _ (fun c hc => by simp [(h0 c hc).1]), sum_map_const]; simp
      have s3 : ((colorings rest).map (fun c => if x ∈ x :: c.2.1 then 1 else 0)).sum = 3 ^ rest.length := by
        rw [sum_map_eq _ (fun _ => 1) _ (fun c _ => by simp), sum_map_const, colorings_length]; omega
      have s4 : ((colorings rest).map (fun c => if x ∈ c.2.1 then 1 else 0)).sum = 0 := by
        rw [sum_map_eq _ (fun _ => 0) _ (fun c hc => by simp [(h0 c hc).2.1]), sum_map_const]; simp
      have s5 : ((colorings rest).map (fun c => if x ∈ x :: c.2.2 then 1 else 0)).sum = 3 ^ rest.length := by
        rw [sum_map_eq _ (fun _ => 1) _ (fun c _ => by simp), sum_map_const, colorings_length]; omega
      have s6 : ((colorings rest).map (fun c => if x ∈ c.2.2 then 1 else 0)).sum = 0 := by
        rw [sum_map_eq _ (fun _ => 0) _ (fun c hc => by simp [(h0 c hc).2.2]), sum_map_const]; simp
      refine ⟨by rw [s1, s2]; simp, by rw [s3, s4]; simp, by rw [s5, s6]; simp⟩
    · have hne : x ≠ y := fun h => hnd.1 (h ▸ hx')
      rcases ih hnd.2 hx' with ⟨ih1, ih2, ih3⟩
      have hpos : 1 ≤ rest.length := List.length_pos_of_mem hx'
      have hpow : 3 ^ rest.length = 3 * 3 ^ (rest.length - 1) := by
        cases hlen : rest.length with
        | zero => omega
        | succ k => simp [Nat.pow_succ]; omega
      have e1 : (fun c : List Nat × List Nat × List Nat => if x ∈ y :: c.1 then 1 else 0) =
          (fun c => if x ∈ c.1 then 1 else 0) := by funext c; simp [hne]
      have e2 : (fun c : List Nat × List Nat × List Nat => if x ∈ y :: c.2.1 then 1 else 0) =
          (fun c => if x ∈ c.2.1 then 1 else 0) := by funext c; simp [hne]
      have e3 : (fun c : List Nat × List Nat × List Nat => if x ∈ y :: c.2.2 then 1 else 0) =
          (fun c => if x ∈ c.2.2 then 1 else 0) := by funext c; simp [hne]
      refine ⟨?_, ?_, ?_⟩
      · rw [e1, ih1]; simp [hpow]; omega
      · rw [e2, ih2]; simp [hpow]; omega
      · rw [e3, ih3]; simp [hpow]; omega

private def inPart (k : Nat) (x : Nat) (c : List Nat × List Nat × List Nat) : Prop :=
  if k = 0 then x ∈ c.1 else if k = 1 then x ∈ c.2.1 else x ∈ c.2.2

private instance (k x c) : Decidable (inPart k x c) := by
  unfold inPart; infer_instance

private theorem sum_colorings_single_part (H : List Nat) (hH : H.Nodup) (x : Nat) (hx : x ∈ H) (k : Nat) :
    ((colorings H).map (fun c => if inPart k x c then 1 else 0)).sum = 3 ^ (H.length - 1) := by
  rcases sum_colorings_single H hH x hx with ⟨h0, h1, h2⟩
  unfold inPart
  by_cases hk0 : k = 0
  · subst hk0; exact h0
  · by_cases hk1 : k = 1
    · subst hk1; simp [h1]
    · simp [hk0, hk1, h2]

private theorem sum_colorings_pair (H : List Nat) (hH : H.Nodup)
    (u v : Nat) (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) (k1 k2 : Nat) (hk1 : k1 ≤ 2) (hk2 : k2 ≤ 2) :
    ((colorings H).map (fun c => if inPart k1 u c ∧ inPart k2 v c then 1 else 0)).sum = 3 ^ (H.length - 2) := by
  induction H with
  | nil => cases hu
  | cons y rest ih =>
    have hnd := List.nodup_cons.mp hH
    have hval := colorings_valid rest hnd.2
    simp only [colorings, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.length_cons]
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hv' : v ∈ rest := by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact hv'
      have hu_out : ∀ c ∈ colorings rest, u ∉ c.1 ∧ u ∉ c.2.1 ∧ u ∉ c.2.2 := by
        intro c hc; rcases hval c hc with ⟨_, _, _, m1, m2, m3, _, _, _⟩
        exact ⟨fun h => hnd.1 (m1 u h), fun h => hnd.1 (m2 u h), fun h => hnd.1 (m3 u h)⟩
      have hsing := sum_colorings_single_part rest hnd.2 v hv' k2
      have hsub_len : rest.length + 1 - 2 = rest.length - 1 := by omega
      rw [hsub_len]
      have h0_fn : ∀ f : List Nat × List Nat × List Nat → Nat,
          (∀ c ∈ colorings rest, f c = 0) → ((colorings rest).map f).sum = 0 := by
        intro f hf; rw [sum_map_eq f (fun _ => 0) _ hf, sum_map_const]; simp
      have hmatch : ∀ p : Nat, p ≤ 2 →
          ((colorings rest).map (fun c => if inPart k1 u (if p = 0 then (u :: c.1, c.2.1, c.2.2) else if p = 1 then (c.1, u :: c.2.1, c.2.2) else (c.1, c.2.1, u :: c.2.2)) ∧ inPart k2 v (if p = 0 then (u :: c.1, c.2.1, c.2.2) else if p = 1 then (c.1, u :: c.2.1, c.2.2) else (c.1, c.2.1, u :: c.2.2)) then 1 else 0)).sum =
          if k1 = p then 3 ^ (rest.length - 1) else 0 := by
        intro p hp_le
        by_cases hkp : k1 = p
        · subst hkp
          simp only [↓reduceIte]; rw [← hsing]
          apply sum_map_eq; intro c _
          unfold inPart
          by_cases h0 : k1 = 0
          · subst h0; simp [Ne.symm huv]
          · by_cases h1 : k1 = 1
            · subst h1; simp [Ne.symm huv]
            · have h2 : k1 = 2 := by omega
              subst h2; simp [Ne.symm huv]
        · simp only [hkp, ↓reduceIte]
          apply h0_fn; intro c hc
          have ho := hu_out c hc
          unfold inPart
          by_cases h0 : k1 = 0
          · subst h0; have hp0 : p ≠ 0 := Ne.symm hkp; by_cases hp1 : p = 1 <;> simp [hp0, hp1, ho.1]
          · by_cases h1 : k1 = 1
            · subst h1; have hp1 : p ≠ 1 := Ne.symm hkp; by_cases hp0 : p = 0 <;> simp [hp0, hp1, ho.2.1]
            · have h2 : k1 = 2 := by omega
              subst h2; by_cases hp0 : p = 0
              · simp [hp0, ho.2.2]
              · by_cases hp1 : p = 1
                · simp [hp1, ho.2.2]
                · exfalso; exact hkp (by omega)
      have hm0 := hmatch 0 (by omega); simp only [↓reduceIte] at hm0
      have hm1 := hmatch 1 (by omega); simp only [Nat.one_ne_zero, ↓reduceIte] at hm1
      have hm2 := hmatch 2 (by omega); simp only [Nat.reduceEqDiff, ↓reduceIte] at hm2
      rw [hm0, hm1, hm2]
      by_cases h0 : k1 = 0
      · subst h0; simp
      · by_cases h1 : k1 = 1
        · subst h1; simp
        · have h2 : k1 = 2 := by omega
          subst h2; simp
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have hv_out : ∀ c ∈ colorings rest, v ∉ c.1 ∧ v ∉ c.2.1 ∧ v ∉ c.2.2 := by
          intro c hc; rcases hval c hc with ⟨_, _, _, m1, m2, m3, _, _, _⟩
          exact ⟨fun h => hnd.1 (m1 v h), fun h => hnd.1 (m2 v h), fun h => hnd.1 (m3 v h)⟩
        have hsing := sum_colorings_single_part rest hnd.2 u hu' k1
        have hsub_len : rest.length + 1 - 2 = rest.length - 1 := by omega
        rw [hsub_len]
        have h0_fn : ∀ f : List Nat × List Nat × List Nat → Nat,
            (∀ c ∈ colorings rest, f c = 0) → ((colorings rest).map f).sum = 0 := by
          intro f hf; rw [sum_map_eq f (fun _ => 0) _ hf, sum_map_const]; simp
        have hmatch : ∀ p : Nat, p ≤ 2 →
            ((colorings rest).map (fun c => if inPart k1 u (if p = 0 then (v :: c.1, c.2.1, c.2.2) else if p = 1 then (c.1, v :: c.2.1, c.2.2) else (c.1, c.2.1, v :: c.2.2)) ∧ inPart k2 v (if p = 0 then (v :: c.1, c.2.1, c.2.2) else if p = 1 then (c.1, v :: c.2.1, c.2.2) else (c.1, c.2.1, v :: c.2.2)) then 1 else 0)).sum =
            if k2 = p then 3 ^ (rest.length - 1) else 0 := by
          intro p hp_le
          by_cases hkp : k2 = p
          · subst hkp
            simp only [↓reduceIte]; rw [← hsing]
            apply sum_map_eq; intro c _
            unfold inPart
            by_cases h0 : k2 = 0
            · subst h0; simp [huv]
            · by_cases h1 : k2 = 1
              · subst h1; simp [huv]
              · have h2 : k2 = 2 := by omega
                subst h2; simp [huv]
          · simp only [hkp, ↓reduceIte]
            apply h0_fn; intro c hc
            have ho := hv_out c hc
            unfold inPart
            by_cases h0 : k2 = 0
            · subst h0; have hp0 : p ≠ 0 := Ne.symm hkp; by_cases hp1 : p = 1 <;> simp [hp0, hp1, ho.1]
            · by_cases h1 : k2 = 1
              · subst h1; have hp1 : p ≠ 1 := Ne.symm hkp; by_cases hp0 : p = 0 <;> simp [hp0, hp1, ho.2.1]
              · have h2 : k2 = 2 := by omega
                subst h2; by_cases hp0 : p = 0
                · simp [hp0, ho.2.2]
                · by_cases hp1 : p = 1
                  · simp [hp1, ho.2.2]
                  · exfalso; exact hkp (by omega)
        have hm0 := hmatch 0 (by omega); simp only [↓reduceIte] at hm0
        have hm1 := hmatch 1 (by omega); simp only [Nat.one_ne_zero, ↓reduceIte] at hm1
        have hm2 := hmatch 2 (by omega); simp only [Nat.reduceEqDiff, ↓reduceIte] at hm2
        rw [hm0, hm1, hm2]
        by_cases h0 : k2 = 0
        · subst h0; simp
        · by_cases h1 : k2 = 1
          · subst h1; simp
          · have h2 : k2 = 2 := by omega
            subst h2; simp
      · have huy : u ≠ y := fun h => hnd.1 (h ▸ hu')
        have hvy : v ≠ y := fun h => hnd.1 (h ▸ hv')
        have hih := ih hnd.2 hu' hv'
        have hlen2 : 2 ≤ rest.length := by
          have h1 : 1 ≤ rest.length := List.length_pos_of_mem hu'
          have hne_len : (rest.filter (fun z => z != u)).length = rest.length - 1 :=
            filter_length_ne_nodup rest hnd.2 u hu'
          have hv_in : v ∈ rest.filter (fun z => z != u) :=
            List.mem_filter.mpr ⟨hv', bne_iff_ne.mpr (Ne.symm huv)⟩
          have h2 : 1 ≤ (rest.filter (fun z => z != u)).length := List.length_pos_of_mem hv_in
          omega
        have hpow : 3 ^ (rest.length + 1 - 2) = 3 * 3 ^ (rest.length - 2) := by
          have : rest.length + 1 - 2 = (rest.length - 2) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have e0 : ((colorings rest).map (fun c => if inPart k1 u (y :: c.1, c.2.1, c.2.2) ∧ inPart k2 v (y :: c.1, c.2.1, c.2.2) then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
          rw [← hih]; apply sum_map_eq; intro c _; unfold inPart; simp [huy, hvy]
        have e1 : ((colorings rest).map (fun c => if inPart k1 u (c.1, y :: c.2.1, c.2.2) ∧ inPart k2 v (c.1, y :: c.2.1, c.2.2) then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
          rw [← hih]; apply sum_map_eq; intro c _; unfold inPart; simp [huy, hvy]
        have e2 : ((colorings rest).map (fun c => if inPart k1 u (c.1, c.2.1, y :: c.2.2) ∧ inPart k2 v (c.1, c.2.1, y :: c.2.2) then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
          rw [← hih]; apply sum_map_eq; intro c _; unfold inPart; simp [huy, hvy]
        rw [e0, e1, e2, hpow]; omega

private theorem sum_colorings_triple (H : List Nat) (hH : H.Nodup)
    (x y z : Nat) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((colorings H).map (fun c => if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 3 ^ (H.length - 3) := by
  induction H with
  | nil => cases hx
  | cons w rest ih =>
    have hnd := List.nodup_cons.mp hH
    have hval := colorings_valid rest hnd.2
    simp only [colorings, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.length_cons]
    have h0_fn : ∀ f : List Nat × List Nat × List Nat → Nat,
        (∀ c ∈ colorings rest, f c = 0) → ((colorings rest).map f).sum = 0 := by
      intro f hf; rw [sum_map_eq f (fun _ => 0) _ hf, sum_map_const]; simp
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hxy)
      have hz' : z ∈ rest := (List.mem_cons.mp hz).resolve_left (Ne.symm hxz)
      have hp := sum_colorings_pair rest hnd.2 y z hy' hz' hyz 1 2 (by omega) (by omega)
      have s1 : ((colorings rest).map (fun c => if x ∈ x :: c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
        rw [← hp]; apply sum_map_eq; intro c _; unfold inPart; simp
      have s2 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ x :: c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 0 := by
        apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, m1, _, _, _, _, _⟩
        have hxout : x ∉ c.1 := fun h => hnd.1 (m1 x h)
        simp [hxout]
      have s3 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ x :: c.2.2 then 1 else 0)).sum = 0 := by
        apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, m1, _, _, _, _, _⟩
        have hxout : x ∉ c.1 := fun h => hnd.1 (m1 x h)
        simp [hxout]
      rw [s1, s2, s3]; have : rest.length + 1 - 3 = rest.length - 2 := by omega
      rw [this]; omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hz' : z ∈ rest := (List.mem_cons.mp hz).resolve_left (Ne.symm hyz)
        have hp := sum_colorings_pair rest hnd.2 x z hx' hz' hxz 0 2 (by omega) (by omega)
        have s1 : ((colorings rest).map (fun c => if x ∈ y :: c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 0 := by
          apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, _, m2, _, _, _, _⟩
          have hyout : y ∉ c.2.1 := fun h => hnd.1 (m2 y h)
          simp [hyout]
        have s2 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ y :: c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
          rw [← hp]; apply sum_map_eq; intro c _; unfold inPart; simp
        have s3 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ y :: c.2.2 then 1 else 0)).sum = 0 := by
          apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, _, m2, _, _, _, _⟩
          have hyout : y ∉ c.2.1 := fun h => hnd.1 (m2 y h)
          simp [hyout]
        rw [s1, s2, s3]; have : rest.length + 1 - 3 = rest.length - 2 := by omega
        rw [this]; omega
      · rcases List.mem_cons.mp hz with rfl | hz'
        · have hp := sum_colorings_pair rest hnd.2 x y hx' hy' hxy 0 1 (by omega) (by omega)
          have s1 : ((colorings rest).map (fun c => if x ∈ z :: c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 0 := by
            apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, _, _, m3, _, _, _⟩
            have hzout : z ∉ c.2.2 := fun h => hnd.1 (m3 z h)
            simp [hzout]
          have s2 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ z :: c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 0 := by
            apply h0_fn; intro c hc; rcases hval c hc with ⟨_, _, _, _, _, m3, _, _, _⟩
            have hzout : z ∉ c.2.2 := fun h => hnd.1 (m3 z h)
            simp [hzout]
          have s3 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ z :: c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 2) := by
            rw [← hp]; apply sum_map_eq; intro c _; unfold inPart; simp
          rw [s1, s2, s3]; have : rest.length + 1 - 3 = rest.length - 2 := by omega
          rw [this]; omega
        · have hxw : x ≠ w := fun h => hnd.1 (h ▸ hx')
          have hyw : y ≠ w := fun h => hnd.1 (h ▸ hy')
          have hzw : z ≠ w := fun h => hnd.1 (h ▸ hz')
          have hih := ih hnd.2 hx' hy' hz'
          have hlen3 : 3 ≤ rest.length := by
            have hne1 : (rest.filter (fun u => u != x)).length = rest.length - 1 :=
              filter_length_ne_nodup rest hnd.2 x hx'
            have hnd1 : (rest.filter (fun u => u != x)).Nodup := hnd.2.filter _
            have hy1 : y ∈ rest.filter (fun u => u != x) := List.mem_filter.mpr ⟨hy', bne_iff_ne.mpr (Ne.symm hxy)⟩
            have hne2 : ((rest.filter (fun u => u != x)).filter (fun u => u != y)).length =
                (rest.filter (fun u => u != x)).length - 1 :=
              filter_length_ne_nodup _ hnd1 y hy1
            have hz2 : z ∈ (rest.filter (fun u => u != x)).filter (fun u => u != y) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hz', bne_iff_ne.mpr (Ne.symm hxz)⟩, bne_iff_ne.mpr (Ne.symm hyz)⟩
            have hpos := List.length_pos_of_mem hz2
            omega
          have hpow : 3 ^ (rest.length + 1 - 3) = 3 * 3 ^ (rest.length - 3) := by
            have : rest.length + 1 - 3 = (rest.length - 3) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          have e1 : ((colorings rest).map (fun c => if x ∈ w :: c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 3) := by
            rw [← hih]; apply sum_map_eq; intro c _; simp [hxw]
          have e2 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ w :: c.2.1 ∧ z ∈ c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 3) := by
            rw [← hih]; apply sum_map_eq; intro c _; simp [hyw]
          have e3 : ((colorings rest).map (fun c => if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ w :: c.2.2 then 1 else 0)).sum = 3 ^ (rest.length - 3) := by
            rw [← hih]; apply sum_map_eq; intro c _; simp [hzw]
          rw [e1, e2, e3, hpow]; omega

private theorem filter_sublist_eq {L H : List Nat} (hL : L.Nodup) (hH : H.Nodup)
    (hsub : ∀ x ∈ L, x ∈ H) (p : Nat → Bool) :
    (L.filter p).length = (H.filter (fun x => (decide (x ∈ L)) && p x)).length := by
  rw [filter_length_eq_sum, filter_length_eq_sum]
  induction H generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons a _ => exfalso; exact List.not_mem_nil (hsub a List.mem_cons_self)
  | cons y rest ih =>
    have hndH := List.nodup_cons.mp hH
    by_cases hy : y ∈ L
    · let L' := L.filter (fun z => z != y)
      have hL'_nd : L'.Nodup := hL.filter _
      have hL'_sub : ∀ x ∈ L', x ∈ rest := by
        intro x hx
        rw [List.mem_filter] at hx
        rcases List.mem_cons.mp (hsub x hx.1) with rfl | hrest
        · simp at hx
        · exact hrest
      have hsplitL := filter_length_split L p (fun z => z == y)
      have hp1 : (L.filter (fun z => p z && !(z == y))).length = (L'.filter p).length := by
        dsimp only [L']; rw [List.filter_filter]; simp [bne]
      have hp2 : (L.filter (fun z => p z && (z == y))).length = if p y then 1 else 0 := by
        cases hpy : p y
        · have : (fun z => p z && (z == y)) = (fun _ => false) := by
            funext z; by_cases hzy : z = y
            · subst hzy; simp [hpy]
            · simp [beq_false_of_ne hzy]
          rw [this]; simp
        · have : (fun z => p z && (z == y)) = (fun z => z == y) := by
            funext z; by_cases hzy : z = y
            · subst hzy; simp [hpy]
            · simp [beq_false_of_ne hzy]
          rw [this]; exact filter_length_eq_one_of_nodup L hL y hy
      have hih := ih hL'_nd hndH.2 hL'_sub
      have hrest_eq : (rest.map (fun x => if (decide (x ∈ L') && p x) = true then 1 else 0)).sum =
          (rest.map (fun x => if (decide (x ∈ L) && p x) = true then 1 else 0)).sum := by
        apply sum_map_eq; intro x hx
        have hxy : x ≠ y := fun h => hndH.1 (h ▸ hx)
        have : (x ∈ L') ↔ (x ∈ L) := by simp [L', List.mem_filter, bne_iff_ne, hxy]
        simp [this]
      rw [← filter_length_eq_sum] at hih ⊢
      rw [hsplitL, hp1, hp2, hih, hrest_eq]
      simp only [List.map_cons, List.sum_cons, decide_eq_true hy, Bool.true_and]
      omega
    · have hsub' : ∀ x ∈ L, x ∈ rest := by
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | hrest
        · exact absurd hx hy
        · exact hrest
      have hih := ih hL hndH.2 hsub'
      simp only [List.map_cons, List.sum_cons, decide_eq_false hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact hih

private theorem countPairs_sublist_eq {A B H : List Nat} (hA : A.Nodup) (hB : B.Nodup) (hH : H.Nodup)
    (hsubA : ∀ x ∈ A, x ∈ H) (hsubB : ∀ y ∈ B, y ∈ H) (p : Nat → Nat → Bool) :
    countPairs A B p = countPairs H H (fun x y => decide (x ∈ A) && decide (y ∈ B) && p x y) := by
  unfold countPairs
  have h1 : (A.map (fun x => (B.filter (fun y => p x y)).length)).sum =
      (H.map (fun x => if x ∈ A then (B.filter (fun y => p x y)).length else 0)).sum := by
    have hsw : ∀ xs : List Nat, xs.Nodup → (∀ z ∈ xs, z ∈ H) →
        (xs.map (fun x => (B.filter (fun y => p x y)).length)).sum =
        (H.map (fun x => if x ∈ xs then (B.filter (fun y => p x y)).length else 0)).sum := by
      intro xs hxs hsubxs
      have hf : ∀ y ∈ B, (xs.filter (fun x => p x y)).length =
          (H.filter (fun x => decide (x ∈ xs) && p x y)).length :=
        fun y _ => filter_sublist_eq hxs hH hsubxs (fun x => p x y)
      calc (xs.map (fun x => (B.filter (fun y => p x y)).length)).sum
          = (B.map (fun y => (xs.filter (fun x => p x y)).length)).sum := countPairs_swap xs B p
        _ = (B.map (fun y => (H.filter (fun x => decide (x ∈ xs) && p x y)).length)).sum :=
            sum_map_eq _ _ B hf
        _ = (H.map (fun x => (B.filter (fun y => decide (x ∈ xs) && p x y)).length)).sum :=
            countPairs_swap B H (fun y x => decide (x ∈ xs) && p x y)
        _ = (H.map (fun x => if x ∈ xs then (B.filter (fun y => p x y)).length else 0)).sum := by
            apply sum_map_eq; intro x _
            by_cases hx : x ∈ xs
            · simp [hx]
            · simp [hx]
    exact hsw A hA hsubA
  rw [h1]
  apply sum_map_eq; intro x _
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte]
    exact filter_sublist_eq hB hH hsubB (fun y => p x y)
  · simp [hx, filter_false_length]

private theorem countTriples_sublist_eq {T A B H : List Nat}
    (hT : T.Nodup) (hA : A.Nodup) (hB : B.Nodup) (hH : H.Nodup)
    (hsubT : ∀ x ∈ T, x ∈ H) (hsubA : ∀ y ∈ A, y ∈ H) (hsubB : ∀ z ∈ B, z ∈ H)
    (q : Nat → Nat → Nat → Bool) :
    countTriples T A B q =
      (H.map (fun x => (H.map (fun y => (H.map (fun z =>
        if x ∈ T ∧ y ∈ A ∧ z ∈ B ∧ q x y z = true then 1 else 0)).sum)).sum)).sum := by
  unfold countTriples
  have hinner : ∀ x : Nat, countPairs A B (fun y z => q x y z) =
      (H.map (fun y => (H.map (fun z => if y ∈ A ∧ z ∈ B ∧ q x y z = true then 1 else 0)).sum)).sum := by
    intro x
    rw [countPairs_sublist_eq hA hB hH hsubA hsubB (fun y z => q x y z)]
    unfold countPairs
    apply sum_map_eq; intro y _
    rw [filter_length_eq_sum]
    apply sum_map_eq; intro z _
    by_cases hy : y ∈ A <;> by_cases hz : z ∈ B <;> cases hq : q x y z <;> simp [hy, hz, hq]
  have h1 : (T.map (fun x => countPairs A B (fun y z => q x y z))).sum =
      (H.map (fun x => if x ∈ T then countPairs A B (fun y z => q x y z) else 0)).sum := by
    -- Express via sum_map_swap on H × H
    have hsw : (T.map (fun x => countPairs A B (fun y z => q x y z))).sum =
        (H.map (fun y => (H.map (fun z => (T.filter (fun x => decide (y ∈ A) && decide (z ∈ B) && q x y z)).length)).sum)).sum := by
      have step1 : (T.map (fun x => countPairs A B (fun y z => q x y z))).sum =
          (T.map (fun x => (H.map (fun y => (H.map (fun z => if decide (y ∈ A) && decide (z ∈ B) && q x y z then 1 else 0)).sum)).sum)).sum := by
        apply sum_map_eq; intro x _
        rw [hinner x]; apply sum_map_eq; intro y _; apply sum_map_eq; intro z _
        by_cases hy : y ∈ A <;> by_cases hz : z ∈ B <;> cases hq : q x y z <;> simp [hy, hz]
      rw [step1, sum_map_swap T H]
      apply sum_map_eq; intro y _
      rw [sum_map_swap T H]
      apply sum_map_eq; intro z _
      rw [filter_length_eq_sum]
    rw [hsw]
    have hsw2 : (H.map (fun y => (H.map (fun z => (T.filter (fun x => decide (y ∈ A) && decide (z ∈ B) && q x y z)).length)).sum)).sum =
        (H.map (fun y => (H.map (fun z => (H.filter (fun x => decide (x ∈ T) && (decide (y ∈ A) && decide (z ∈ B) && q x y z))).length)).sum)).sum := by
      apply sum_map_eq; intro y _; apply sum_map_eq; intro z _
      exact filter_sublist_eq hT hH hsubT _
    rw [hsw2]
    have hback : (H.map (fun y => (H.map (fun z => (H.filter (fun x => decide (x ∈ T) && (decide (y ∈ A) && decide (z ∈ B) && q x y z))).length)).sum)).sum =
        (H.map (fun x => (H.map (fun y => (H.map (fun z => if decide (x ∈ T) && (decide (y ∈ A) && decide (z ∈ B) && q x y z) then 1 else 0)).sum)).sum)).sum := by
      have s1 : ∀ y : Nat, (H.map (fun z => (H.filter (fun x => decide (x ∈ T) && (decide (y ∈ A) && decide (z ∈ B) && q x y z))).length)).sum =
          (H.map (fun x => (H.map (fun z => if decide (x ∈ T) && (decide (y ∈ A) && decide (z ∈ B) && q x y z) then 1 else 0)).sum)).sum := by
        intro y
        rw [← sum_map_swap H H]
        apply sum_map_eq; intro z _; exact filter_length_eq_sum H _
      rw [sum_map_eq _ _ H (fun y _ => s1 y), sum_map_swap H H]
    rw [hback]
    apply sum_map_eq; intro x _
    by_cases hx : x ∈ T
    · simp only [hx, ↓reduceIte]
      rw [hinner x]; apply sum_map_eq; intro y _; apply sum_map_eq; intro z _
      by_cases hy : y ∈ A <;> by_cases hz : z ∈ B <;> cases hq : q x y z <;> simp [hy, hz]
    · simp [hx, sum_map_const]
  rw [h1]
  apply sum_map_eq; intro x _
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte, true_and]
    exact hinner x
  · simp only [hx, ↓reduceIte, false_and]
    symm
    rw [sum_map_eq _ (fun _ => 0) H (fun _ _ => by rw [sum_map_const]; simp), sum_map_const]; simp

private theorem sum_colorings_pair_count (H : List Nat) (hH : H.Nodup) (k1 k2 : Nat) (hk1 : k1 ≤ 2) (hk2 : k2 ≤ 2) :
    ((colorings H).map (fun c =>
      let P1 := if k1 = 0 then c.1 else if k1 = 1 then c.2.1 else c.2.2
      let P2 := if k2 = 0 then c.1 else if k2 = 1 then c.2.1 else c.2.2
      countPairs P1 P2 (fun u v => u != v))).sum = 3 ^ (H.length - 2) * (H.length * (H.length - 1)) := by
  have hval := colorings_valid H hH
  have hrewrite : ∀ c ∈ colorings H,
      (let P1 := if k1 = 0 then c.1 else if k1 = 1 then c.2.1 else c.2.2
       let P2 := if k2 = 0 then c.1 else if k2 = 1 then c.2.1 else c.2.2
       countPairs P1 P2 (fun u v => u != v)) =
      (H.map (fun u => (H.map (fun v => if u ≠ v ∧ inPart k1 u c ∧ inPart k2 v c then 1 else 0)).sum)).sum := by
    intro c hc
    rcases hval c hc with ⟨n1, n2, n3, m1, m2, m3, _, _, _⟩
    dsimp only
    have hP1nd : (if k1 = 0 then c.1 else if k1 = 1 then c.2.1 else c.2.2).Nodup := by
      split; exact n1; split; exact n2; exact n3
    have hP2nd : (if k2 = 0 then c.1 else if k2 = 1 then c.2.1 else c.2.2).Nodup := by
      split; exact n1; split; exact n2; exact n3
    have hP1sub : ∀ x ∈ (if k1 = 0 then c.1 else if k1 = 1 then c.2.1 else c.2.2), x ∈ H := by
      split; exact m1; split; exact m2; exact m3
    have hP2sub : ∀ x ∈ (if k2 = 0 then c.1 else if k2 = 1 then c.2.1 else c.2.2), x ∈ H := by
      split; exact m1; split; exact m2; exact m3
    rw [countPairs_sublist_eq hP1nd hP2nd hH hP1sub hP2sub (fun u v => u != v)]
    unfold countPairs
    apply sum_map_eq; intro u _
    rw [filter_length_eq_sum]
    apply sum_map_eq; intro v _
    have hp1 : (u ∈ if k1 = 0 then c.1 else if k1 = 1 then c.2.1 else c.2.2) ↔ inPart k1 u c := by
      unfold inPart; split; rfl; split; rfl; rfl
    have hp2 : (v ∈ if k2 = 0 then c.1 else if k2 = 1 then c.2.1 else c.2.2) ↔ inPart k2 v c := by
      unfold inPart; split; rfl; split; rfl; rfl
    by_cases huv : u = v
    · subst huv; simp
    · by_cases h1 : inPart k1 u c <;> by_cases h2 : inPart k2 v c <;>
        simp [huv, bne_iff_ne, hp1, hp2, h1, h2]
  rw [sum_map_eq _ _ (colorings H) hrewrite]
  rw [sum_map_swap (colorings H) H]
  have hsw2 : ∀ u ∈ H,
      ((colorings H).map (fun c => (H.map (fun v => if u ≠ v ∧ inPart k1 u c ∧ inPart k2 v c then 1 else 0)).sum)).sum =
      (H.map (fun v => if u ≠ v then 3 ^ (H.length - 2) else 0)).sum := by
    intro u hu
    rw [sum_map_swap (colorings H) H]
    apply sum_map_eq; intro v hv
    by_cases huv : u = v
    · subst huv; simp [sum_map_const]
    · simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      exact sum_colorings_pair H hH u v hu hv huv k1 k2 hk1 hk2
  rw [sum_map_eq _ _ H hsw2]
  have hmul : (H.map (fun u => (H.map (fun v => if u ≠ v then 3 ^ (H.length - 2) else 0)).sum)).sum =
      3 ^ (H.length - 2) * countPairs H H (fun u v => u != v) := by
    unfold countPairs
    rw [← sum_map_mul_left]
    apply sum_map_eq; intro u _
    rw [filter_length_eq_sum, ← sum_map_mul_left]
    apply sum_map_eq; intro v _
    by_cases huv : u = v <;> simp [huv, bne_iff_ne]
  rw [hmul, countPairs_ne_self H hH]

/-! ## Section 7: Main Theorem — Füredi (1984) Theorem 1.2 (r = 3) -/

theorem theorem32_furedi_1984_bound
    (H : List Nat) (hH : H.Nodup)
    (inF : Nat → Nat → Nat → Bool) (hG : Graph3 inF) (hF : E643Free inF) :
    2 * countTriples H H H inF ≤ 21 * (H.length * (H.length - 1)) := by
  by_cases hlen : H.length < 3
  · -- For H.length < 3, countTriples H H H inF = 0
    have h0 : countTriples H H H inF = 0 := by
      unfold countTriples countPairs
      rw [sum_map_eq _ (fun _ => 0) H]
      · rw [sum_map_const]; simp
      · intro x hx
        rw [sum_map_eq _ (fun _ => 0) H]
        · rw [sum_map_const]; simp
        · intro y hy
          rw [filter_length_eq_sum]
          rw [sum_map_eq _ (fun _ => 0) H]
          · rw [sum_map_const]; simp
          · intro z hz
            cases hxyz : inF x y z
            · simp [hxyz]
            · exfalso
              rcases hG.ne_of_true hxyz with ⟨hxy, hxz, hyz⟩
              have hne1 := filter_length_ne_nodup H hH x hx
              have hy1 : y ∈ H.filter (fun u => u != x) := List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr (Ne.symm hxy)⟩
              have hne2 := filter_length_ne_nodup _ (hH.filter _) y hy1
              have hz2 : z ∈ (H.filter (fun u => u != x)).filter (fun u => u != y) :=
                List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hz, bne_iff_ne.mpr (Ne.symm hxz)⟩, bne_iff_ne.mpr (Ne.symm hyz)⟩
              have hpos := List.length_pos_of_mem hz2
              omega
    omega
  · -- H.length ≥ 3: average furedi_3partite over all 3^h colorings
    have hval := colorings_valid H hH
    have hpointwise : ∀ c ∈ colorings H,
        2 * countTriples c.1 c.2.1 c.2.2 inF ≤
          countPairs c.1 c.2.1 (fun u v => u != v) +
          countPairs c.1 c.2.2 (fun u v => u != v) +
          countPairs c.1 c.1 (fun u v => u != v) +
          2 * countPairs c.2.1 c.2.1 (fun u v => u != v) +
          2 * countPairs c.2.2 c.2.2 (fun u v => u != v) := by
      intro c hc
      rcases hval c hc with ⟨n1, n2, n3, _, _, _, d12, d13, d23⟩
      have h3p := furedi_3partite inF hF c.1 c.2.1 c.2.2 n1 n2 n3 d12 d13 d23
      have heq12 : countPairs c.1 c.2.1 (fun u v => u != v) = c.1.length * c.2.1.length := by
        unfold countPairs
        have : ∀ u ∈ c.1, (c.2.1.filter (fun v => u != v)).length = c.2.1.length := by
          intro u hu
          rw [filter_length_eq_sum]
          rw [sum_map_eq _ (fun _ => 1) c.2.1 (fun v hv => by
            have hne : u ≠ v := fun h => d12 u hu (h ▸ hv)
            simp [bne_iff_ne, hne]), sum_map_const]; omega
        rw [sum_map_eq _ (fun _ => c.2.1.length) c.1 this, sum_map_const]
      have heq13 : countPairs c.1 c.2.2 (fun u v => u != v) = c.1.length * c.2.2.length := by
        unfold countPairs
        have : ∀ u ∈ c.1, (c.2.2.filter (fun v => u != v)).length = c.2.2.length := by
          intro u hu
          rw [filter_length_eq_sum]
          rw [sum_map_eq _ (fun _ => 1) c.2.2 (fun v hv => by
            have hne : u ≠ v := fun h => d13 u hu (h ▸ hv)
            simp [bne_iff_ne, hne]), sum_map_const]; omega
        rw [sum_map_eq _ (fun _ => c.2.2.length) c.1 this, sum_map_const]
      rw [heq12, heq13, countPairs_ne_self c.1 n1, countPairs_ne_self c.2.1 n2, countPairs_ne_self c.2.2 n3]
      have hmul : c.1.length * (c.2.1.length + c.2.2.length) = c.1.length * c.2.1.length + c.1.length * c.2.2.length :=
        Nat.mul_add _ _ _
      omega
    have hsum_le := sum_map_le _ _ (colorings H) hpointwise
    -- Evaluate LHS
    have hLHS : ((colorings H).map (fun c => 2 * countTriples c.1 c.2.1 c.2.2 inF)).sum =
        2 * (3 ^ (H.length - 3) * countTriples H H H inF) := by
      rw [sum_map_mul_left]
      congr 1
      have hrew : ∀ c ∈ colorings H, countTriples c.1 c.2.1 c.2.2 inF =
          (H.map (fun x => (H.map (fun y => (H.map (fun z =>
            if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 ∧ inF x y z = true then 1 else 0)).sum)).sum)).sum := by
        intro c hc
        rcases hval c hc with ⟨n1, n2, n3, m1, m2, m3, _, _, _⟩
        exact countTriples_sublist_eq n1 n2 n3 hH m1 m2 m3 inF
      rw [sum_map_eq _ _ (colorings H) hrew]
      rw [sum_map_swap (colorings H) H]
      have hsw : ∀ x ∈ H,
          ((colorings H).map (fun c => (H.map (fun y => (H.map (fun z =>
            if x ∈ c.1 ∧ y ∈ c.2.1 ∧ z ∈ c.2.2 ∧ inF x y z = true then 1 else 0)).sum)).sum)).sum =
          3 ^ (H.length - 3) * countPairs H H (fun y z => inF x y z) := by
        intro x hx
        rw [sum_map_swap (colorings H) H]
        unfold countPairs
        rw [← sum_map_mul_left]
        apply sum_map_eq; intro y hy
        rw [sum_map_swap (colorings H) H, filter_length_eq_sum, ← sum_map_mul_left]
        apply sum_map_eq; intro z hz
        cases hxyz : inF x y z
        · simp [hxyz, sum_map_const]
        · simp only [hxyz, ↓reduceIte, Nat.mul_one, and_true]
          rcases hG.ne_of_true hxyz with ⟨hxy, hxz, hyz⟩
          exact sum_colorings_triple H hH x y z hx hy hz hxy hxz hyz
      rw [sum_map_eq _ _ H hsw, sum_map_mul_left]
      rfl
    -- Evaluate RHS
    have hRHS : ((colorings H).map (fun c =>
          countPairs c.1 c.2.1 (fun u v => u != v) +
          countPairs c.1 c.2.2 (fun u v => u != v) +
          countPairs c.1 c.1 (fun u v => u != v) +
          2 * countPairs c.2.1 c.2.1 (fun u v => u != v) +
          2 * countPairs c.2.2 c.2.2 (fun u v => u != v))).sum =
        7 * (3 ^ (H.length - 2) * (H.length * (H.length - 1))) := by
      rw [sum_map_add, sum_map_add, sum_map_add, sum_map_add, sum_map_mul_left, sum_map_mul_left]
      have p01 := sum_colorings_pair_count H hH 0 1 (by omega) (by omega)
      have p02 := sum_colorings_pair_count H hH 0 2 (by omega) (by omega)
      have p00 := sum_colorings_pair_count H hH 0 0 (by omega) (by omega)
      have p11 := sum_colorings_pair_count H hH 1 1 (by omega) (by omega)
      have p22 := sum_colorings_pair_count H hH 2 2 (by omega) (by omega)
      simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at p01 p02 p00 p11 p22
      rw [p01, p02, p00, p11, p22]
      omega
    rw [hLHS, hRHS] at hsum_le
    have hpow : 3 ^ (H.length - 2) = 3 * 3 ^ (H.length - 3) := by
      have : H.length - 2 = (H.length - 3) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [hpow] at hsum_le
    have hpos : 0 < 3 ^ (H.length - 3) := Nat.pow_pos (by omega)
    have hmul_le : 3 ^ (H.length - 3) * (2 * countTriples H H H inF) ≤
        3 ^ (H.length - 3) * (21 * (H.length * (H.length - 1))) := by
      have h1 : 2 * (3 ^ (H.length - 3) * countTriples H H H inF) =
          3 ^ (H.length - 3) * (2 * countTriples H H H inF) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
      have h2 : 7 * (3 * 3 ^ (H.length - 3) * (H.length * (H.length - 1))) =
          3 ^ (H.length - 3) * (21 * (H.length * (H.length - 1))) := by
        calc 7 * (3 * 3 ^ (H.length - 3) * (H.length * (H.length - 1)))
            = 21 * (3 ^ (H.length - 3) * (H.length * (H.length - 1))) := by
                rw [Nat.mul_assoc 3, ← Nat.mul_assoc 7 3]
          _ = 3 ^ (H.length - 3) * (21 * (H.length * (H.length - 1))) := by
                rw [← Nat.mul_assoc 21, Nat.mul_comm 21, Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left hmul_le hpos


end AlpLab.E643.Furedi1984

/-! ============================================================================
    Section 8: Teorem 32 — Single-File 100% Unconditional Assembly (ALL n >= 13)
    Zero external hypotheses: Füredi (1984) discharged universally via
    AlpLab.E643.Furedi1984.theorem32_furedi_1984_bound.
============================================================================ -/

namespace AlpLab.E643.Teorem32

open AlpLab.E643.Teorem31

private theorem furedi_discharge_all_n
    (H : List Nat) (hH : H.Nodup)
    (inF : Nat → Nat → Nat → Bool)
    (hG : Teorem31.Graph3 inF) (hF : Teorem31.E643Free inF) :
    2 * Teorem31.countTriples H H H inF ≤ 21 * (H.length * (H.length - 1)) := by
  have hG' : Furedi1984.Graph3 inF := ⟨hG.sym12, hG.sym23, hG.irr12⟩
  have hF' : Furedi1984.E643Free inF := hF
  exact Furedi1984.theorem32_furedi_1984_bound H hH inF hG' hF'

/-- Teorem 32A (100% Unconditional Quadratic Star-Stability for ALL n >= 13):
    Eliminates h_furedi completely for all n >= 13, 2 <= d <= floor(n^2 / 19). -/
theorem theorem32A_unconditional_quadratic_star_stability_all_n
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Teorem31.Graph3 inF) (hF : Teorem31.E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ Teorem31.countPairs V' V' (Teorem31.isM v0 inF) / 2)
    (hd_hi : 19 * (Teorem31.countPairs V' V' (Teorem31.isM v0 inF) / 2) ≤ (V'.length + 1) * (V'.length + 1)) :
    Teorem31.countPairs V' V' (Teorem31.isL v0 inF) / 2 + Teorem31.countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 :=
  Teorem31.theorem30_end_to_end_quadratic_star_stability V' v0 inF hnd hv0 hG hF hn hd_lo hd_hi
    (furedi_discharge_all_n (V'.filter (Teorem31.inH V' v0 inF)) (hnd.filter _) inF hG hF)

/-- Teorem 32B (100% Unconditional Global Heavy-Vertex Stability for ALL n >= 13, ALL d >= 2):
    Eliminates h_furedi completely for all n >= 13, all d >= 2, whenever 35 * h <= 4 * n. -/
theorem theorem32B_unconditional_global_heavy_count_all_n
    (V' : List Nat) (v0 : Nat) (inF : Nat → Nat → Nat → Bool)
    (hnd : V'.Nodup) (hv0 : v0 ∉ V')
    (hG : Teorem31.Graph3 inF) (hF : Teorem31.E643Free inF)
    (hn : 13 ≤ V'.length + 1)
    (hd_lo : 2 ≤ Teorem31.countPairs V' V' (Teorem31.isM v0 inF) / 2)
    (hh_bound : 35 * (V'.filter (Teorem31.inH V' v0 inF)).length ≤ 4 * (V'.length + 1)) :
    Teorem31.countPairs V' V' (Teorem31.isL v0 inF) / 2 + Teorem31.countTriples V' V' V' inF / 6 <
      V'.length * (V'.length - 1) / 2 + V'.length / 3 :=
  Teorem31.theorem31B_end_to_end_global_heavy_count V' v0 inF hnd hv0 hG hF hn hd_lo hh_bound
    (furedi_discharge_all_n (V'.filter (Teorem31.inH V' v0 inF)) (hnd.filter _) inF hG hF)

#print axioms AlpLab.E643.Furedi1984.theorem32_furedi_1984_bound
#print axioms theorem32A_unconditional_quadratic_star_stability_all_n
#print axioms theorem32B_unconditional_global_heavy_count_all_n

end AlpLab.E643.Teorem32
