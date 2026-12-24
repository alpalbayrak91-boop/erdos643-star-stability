/-
  AlpLab — Erdős Problem #643 (t = 3)
  Constructive d = 1 witness (n = 3k, k >= 2): an explicit E643-free 3-graph family
  with d = 1 and |F| = S(3k) for all k >= 2.
  Pure-Init Lean 4: ZERO external imports, ZERO sorry, ZERO decide, ZERO warnings.
-/

namespace AlpLab.E643.Teorem30.D1Witness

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

def countPairs (A B : List Nat) (p : Nat → Nat → Bool) : Nat :=
  (A.map (fun x => (B.filter (fun y => p x y)).length)).sum

def countTriples (A B C : List Nat) (q : Nat → Nat → Nat → Bool) : Nat :=
  (A.map (fun x => countPairs B C (fun y z => q x y z))).sum

def isM (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x != y) && !inF v0 x y

def isL (v0 : Nat) (inF : Nat → Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x != y) && inF v0 x y

def isPair12 (u w : Nat) : Bool :=
  (u == 1 && w == 2) || (u == 2 && w == 1)

def isStarEdge (x y z : Nat) : Bool :=
  (x == 0 && !isPair12 y z) || (y == 0 && !isPair12 x z) || (z == 0 && !isPair12 x y)

def isExtra123 (x y z : Nat) : Bool :=
  (x == 1 || x == 2 || x == 3) &&
  (y == 1 || y == 2 || y == 3) &&
  (z == 1 || z == 2 || z == 3)

def isBlockEdge (x y z : Nat) : Bool :=
  decide (3 ≤ x) && decide (3 ≤ y) && decide (3 ≤ z) &&
  (x / 3 == y / 3) && (y / 3 == z / 3)

/-- Explicit 3-graph on {0, 1, ..., 3k-1} with v0 = 0, missing link pair {1, 2} (d = 1),
    extra triple {1, 2, 3}, and disjoint block triples {3j, 3j+1, 3j+2} for 1 <= j < k. -/
def d1Witness (k x y z : Nat) : Bool :=
  (x != y) && (x != z) && (y != z) &&
  decide (x < 3 * k) && decide (y < 3 * k) && decide (z < 3 * k) &&
  (isStarEdge x y z || isExtra123 x y z || isBlockEdge x y z)

def witnessV' : Nat → List Nat
  | 0 => []
  | 1 => [1, 2]
  | m + 2 => (3 * (m + 1)) :: (3 * (m + 1) + 1) :: (3 * (m + 1) + 2) :: witnessV' (m + 1)

theorem isPair12_comm (u w : Nat) : isPair12 u w = isPair12 w u := by
  unfold isPair12
  cases (u == 1) <;> cases (w == 2) <;> cases (u == 2) <;> cases (w == 1) <;> rfl

theorem isStarEdge_sym12 (a b c : Nat) : isStarEdge a b c = isStarEdge b a c := by
  unfold isStarEdge
  rw [isPair12_comm a b]
  cases (a == 0) <;> cases (b == 0) <;> cases (c == 0) <;>
    cases isPair12 b c <;> cases isPair12 a c <;> cases isPair12 b a <;> rfl

theorem isStarEdge_sym23 (a b c : Nat) : isStarEdge a b c = isStarEdge a c b := by
  unfold isStarEdge
  rw [isPair12_comm b c]
  cases (a == 0) <;> cases (b == 0) <;> cases (c == 0) <;>
    cases isPair12 c b <;> cases isPair12 a c <;> cases isPair12 a b <;> rfl

theorem isExtra123_sym12 (a b c : Nat) : isExtra123 a b c = isExtra123 b a c := by
  unfold isExtra123
  cases (a == 1 || a == 2 || a == 3) <;>
    cases (b == 1 || b == 2 || b == 3) <;>
    cases (c == 1 || c == 2 || c == 3) <;> rfl

theorem isExtra123_sym23 (a b c : Nat) : isExtra123 a b c = isExtra123 a c b := by
  unfold isExtra123
  cases (a == 1 || a == 2 || a == 3) <;>
    cases (b == 1 || b == 2 || b == 3) <;>
    cases (c == 1 || c == 2 || c == 3) <;> rfl

theorem isBlockEdge_sym12 (a b c : Nat) : isBlockEdge a b c = isBlockEdge b a c := by
  apply Bool.eq_iff_iff.mpr
  unfold isBlockEdge
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem isBlockEdge_sym23 (a b c : Nat) : isBlockEdge a b c = isBlockEdge a c b := by
  apply Bool.eq_iff_iff.mpr
  unfold isBlockEdge
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem bne_comm_nat (x y : Nat) : (x != y) = (y != x) := by
  by_cases h : x = y
  · subst h; simp
  · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h)]

theorem d1Witness_graph3 (k : Nat) : Graph3 (d1Witness k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    unfold d1Witness
    rw [isStarEdge_sym12, isExtra123_sym12, isBlockEdge_sym12, bne_comm_nat a b]
    cases (b != a) <;> cases (a != c) <;> cases (b != c) <;>
      cases decide (a < 3 * k) <;> cases decide (b < 3 * k) <;> cases decide (c < 3 * k) <;> rfl
  · intro a b c
    unfold d1Witness
    rw [isStarEdge_sym23, isExtra123_sym23, isBlockEdge_sym23, bne_comm_nat b c]
    cases (a != b) <;> cases (a != c) <;> cases (c != b) <;>
      cases decide (a < 3 * k) <;> cases decide (b < 3 * k) <;> cases decide (c < 3 * k) <;> rfl
  · intro a b; simp [d1Witness]

inductive EdgeKind (a b c : Nat) : Prop
  | star : mem3 0 a b c → ¬ (mem3 1 a b c ∧ mem3 2 a b c) → EdgeKind a b c
  | extra : (∀ x, mem3 x a b c ↔ (x = 1 ∨ x = 2 ∨ x = 3)) → EdgeKind a b c
  | block (j : Nat) : 1 ≤ j → (∀ x, mem3 x a b c ↔ x / 3 = j) → EdgeKind a b c

theorem d1Witness_classify {k a b c : Nat} (h : d1Witness k a b c = true) :
    (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ EdgeKind a b c := by
  unfold d1Witness at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, _⟩, _⟩, _⟩, hkind⟩
  refine ⟨⟨hab, hac, hbc⟩, ?_⟩
  rcases hkind with (hstar | hextra) | hblock
  · apply EdgeKind.star
    · unfold isStarEdge at hstar
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hstar
      rcases hstar with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ⟨h1, h2⟩
      unfold isStarEdge isPair12 at hstar
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne] at hstar
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 <;> omega
  · apply EdgeKind.extra
    unfold isExtra123 at hextra
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hextra
    rcases hextra with ⟨⟨ha, hb⟩, hc⟩
    intro x; simp only [mem3]; omega
  · apply EdgeKind.block (a / 3)
    · unfold isBlockEdge at hblock
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hblock
      omega
    · unfold isBlockEdge at hblock
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hblock
      rcases hblock with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hq1⟩, hq2⟩
      intro x; simp only [mem3]; omega

theorem eq_of_union_eq_right {a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Nat}
    (hd12 : ∀ x, ¬ (mem3 x a1 a2 a3 ∧ mem3 x b1 b2 b3))
    (hd34 : ∀ x, ¬ (mem3 x c1 c2 c3 ∧ mem3 x d1 d2 d3))
    (hu : ∀ x, (mem3 x a1 a2 a3 ∨ mem3 x b1 b2 b3) ↔ (mem3 x c1 c2 c3 ∨ mem3 x d1 d2 d3))
    (hBD : ∀ x, mem3 x b1 b2 b3 ↔ mem3 x d1 d2 d3) :
    ∀ x, mem3 x a1 a2 a3 ↔ mem3 x c1 c2 c3 := by
  intro x
  constructor
  · intro ha
    have hcd := (hu x).mp (Or.inl ha)
    rcases hcd with hc | hd
    · exact hc
    · exact False.elim (hd12 x ⟨ha, (hBD x).mpr hd⟩)
  · intro hc
    have hab := (hu x).mpr (Or.inl hc)
    rcases hab with ha | hb
    · exact ha
    · exact False.elim (hd34 x ⟨hc, (hBD x).mp hb⟩)

theorem d1Witness_e643Free (k : Nat) : E643Free (d1Witness k) := by
  intro a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 hA hB hC hD hdAB hdCD hu
  have hAc := d1Witness_classify hA
  have hBc := d1Witness_classify hB
  have hCc := d1Witness_classify hC
  have hDc := d1Witness_classify hD
  have hZeroAC :
      ∀ {p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 : Nat},
        EdgeKind p1 p2 p3 →
        (q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) → EdgeKind q1 q2 q3 →
        EdgeKind r1 r2 r3 →
        (s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3) → EdgeKind s1 s2 s3 →
        (∀ x, ¬ (mem3 x p1 p2 p3 ∧ mem3 x q1 q2 q3)) →
        (∀ x, ¬ (mem3 x r1 r2 r3 ∧ mem3 x s1 s2 s3)) →
        (∀ x, (mem3 x p1 p2 p3 ∨ mem3 x q1 q2 q3) ↔ (mem3 x r1 r2 r3 ∨ mem3 x s1 s2 s3)) →
        mem3 0 p1 p2 p3 → mem3 0 r1 r2 r3 →
        ∀ x, mem3 x q1 q2 q3 ↔ mem3 x s1 s2 s3 := by
    intro p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3
      hpK hqne hqK hrK hsne hsK hdPQ hdRS hPQRS h0P h0R
    have h0nQ : ¬ mem3 0 q1 q2 q3 := fun h => hdPQ 0 ⟨h0P, h⟩
    have h0nS : ¬ mem3 0 s1 s2 s3 := fun h => hdRS 0 ⟨h0R, h⟩
    have hdisj_contra : ∀ {x1 x2 x3 : Nat},
        (x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) →
        (∀ x, mem3 x x1 x2 x3 → mem3 x p1 p2 p3 ∧ x ≠ 0) → False := by
      intro x1 x2 x3 hne hsub
      have h1 := hsub x1 (Or.inl rfl)
      have h2 := hsub x2 (Or.inr (Or.inl rfl))
      have h3 := hsub x3 (Or.inr (Or.inr rfl))
      rcases h0P with rfl | rfl | rfl <;>
        rcases h1.1 with _ | _ | _ <;>
        rcases h2.1 with _ | _ | _ <;>
        rcases h3.1 with _ | _ | _ <;> omega
    cases hqK with
    | star h0 _ => exact False.elim (h0nQ h0)
    | extra hqE =>
      cases hsK with
      | star h0 _ => exact False.elim (h0nS h0)
      | extra hsE => intro x; rw [hqE x, hsE x]
      | block j hj hsB =>
        by_cases hj1 : j = 1
        · subst hj1
          have h1R : mem3 1 r1 r2 r3 := by
            have := (hPQRS 1).mp (Or.inr ((hqE 1).mpr (Or.inl rfl)))
            rcases this with h | h
            · exact h
            · have := (hsB 1).mp h; omega
          have h2R : mem3 2 r1 r2 r3 := by
            have := (hPQRS 2).mp (Or.inr ((hqE 2).mpr (Or.inr (Or.inl rfl))))
            rcases this with h | h
            · exact h
            · have := (hsB 2).mp h; omega
          cases hrK with
          | star _ hno12 => exact False.elim (hno12 ⟨h1R, h2R⟩)
          | extra hE => have := (hE 0).mp h0R; omega
          | block m hm hB => have := (hB 0).mp h0R; omega
        · exfalso
          apply hdisj_contra hsne
          intro x hx
          have hxj : x / 3 = j := (hsB x).mp hx
          have hPQ := (hPQRS x).mpr (Or.inr hx)
          rcases hPQ with hp | hq
          · exact ⟨hp, by omega⟩
          · have := (hqE x).mp hq; omega
    | block j hj hqB =>
      cases hsK with
      | star h0 _ => exact False.elim (h0nS h0)
      | extra hsE =>
        by_cases hj1 : j = 1
        · subst hj1
          have h1P : mem3 1 p1 p2 p3 := by
            have := (hPQRS 1).mpr (Or.inr ((hsE 1).mpr (Or.inl rfl)))
            rcases this with h | h
            · exact h
            · have := (hqB 1).mp h; omega
          have h2P : mem3 2 p1 p2 p3 := by
            have := (hPQRS 2).mpr (Or.inr ((hsE 2).mpr (Or.inr (Or.inl rfl))))
            rcases this with h | h
            · exact h
            · have := (hqB 2).mp h; omega
          cases hpK with
          | star _ hno12 => exact False.elim (hno12 ⟨h1P, h2P⟩)
          | extra hE => have := (hE 0).mp h0P; omega
          | block m hm hB => have := (hB 0).mp h0P; omega
        · exfalso
          apply hdisj_contra hsne
          intro x hx
          have hx123 := (hsE x).mp hx
          have hPQ := (hPQRS x).mpr (Or.inr hx)
          rcases hPQ with hp | hq
          · exact ⟨hp, by omega⟩
          · have := (hqB x).mp hq; omega
      | block m hm hsB =>
        by_cases hjm : j = m
        · subst hjm; intro x; rw [hqB x, hsB x]
        · exfalso
          apply hdisj_contra hsne
          intro x hx
          have hxm : x / 3 = m := (hsB x).mp hx
          have hPQ := (hPQRS x).mpr (Or.inr hx)
          rcases hPQ with hp | hq
          · exact ⟨hp, by omega⟩
          · have := (hqB x).mp hq; omega
  by_cases h0 : mem3 0 a1 a2 a3 ∨ mem3 0 b1 b2 b3
  · have h0' : mem3 0 c1 c2 c3 ∨ mem3 0 d1 d2 d3 := (hu 0).mp h0
    rcases h0 with h0A | h0B <;> rcases h0' with h0C | h0D
    · left
      exact eq_of_union_eq_right hdAB hdCD hu
        (hZeroAC hAc.2 hBc.1 hBc.2 hCc.2 hDc.1 hDc.2 hdAB hdCD hu h0A h0C)
    · right
      have hdDC : ∀ x, ¬ (mem3 x d1 d2 d3 ∧ mem3 x c1 c2 c3) := fun x ⟨h1, h2⟩ => hdCD x ⟨h2, h1⟩
      have hu' : ∀ x, (mem3 x a1 a2 a3 ∨ mem3 x b1 b2 b3) ↔ (mem3 x d1 d2 d3 ∨ mem3 x c1 c2 c3) := by
        intro x; rw [hu x, or_comm]
      exact eq_of_union_eq_right hdAB hdDC hu'
        (hZeroAC hAc.2 hBc.1 hBc.2 hDc.2 hCc.1 hCc.2 hdAB hdDC hu' h0A h0D)
    · right
      have hdBA : ∀ x, ¬ (mem3 x b1 b2 b3 ∧ mem3 x a1 a2 a3) := fun x ⟨h1, h2⟩ => hdAB x ⟨h2, h1⟩
      have hu' : ∀ x, (mem3 x b1 b2 b3 ∨ mem3 x a1 a2 a3) ↔ (mem3 x c1 c2 c3 ∨ mem3 x d1 d2 d3) := by
        intro x; rw [or_comm, hu x]
      exact hZeroAC hBc.2 hAc.1 hAc.2 hCc.2 hDc.1 hDc.2 hdBA hdCD hu' h0B h0C
    · left
      have hdBA : ∀ x, ¬ (mem3 x b1 b2 b3 ∧ mem3 x a1 a2 a3) := fun x ⟨h1, h2⟩ => hdAB x ⟨h2, h1⟩
      have hdDC : ∀ x, ¬ (mem3 x d1 d2 d3 ∧ mem3 x c1 c2 c3) := fun x ⟨h1, h2⟩ => hdCD x ⟨h2, h1⟩
      have hu' : ∀ x, (mem3 x b1 b2 b3 ∨ mem3 x a1 a2 a3) ↔ (mem3 x d1 d2 d3 ∨ mem3 x c1 c2 c3) := by
        intro x; rw [or_comm, hu x, or_comm]
      exact hZeroAC hBc.2 hAc.1 hAc.2 hDc.2 hCc.1 hCc.2 hdBA hdDC hu' h0B h0D
  · have h0nA : ¬ mem3 0 a1 a2 a3 := fun h => h0 (Or.inl h)
    have h0nCD : ¬ (mem3 0 c1 c2 c3 ∨ mem3 0 d1 d2 d3) := fun h => h0 ((hu 0).mpr h)
    have h0nC : ¬ mem3 0 c1 c2 c3 := fun h => h0nCD (Or.inl h)
    have h0nD : ¬ mem3 0 d1 d2 d3 := fun h => h0nCD (Or.inr h)
    cases hAc.2 with
    | star h0' _ => exact False.elim (h0nA h0')
    | extra hAE =>
      have h1CD : mem3 1 c1 c2 c3 ∨ mem3 1 d1 d2 d3 := (hu 1).mp (Or.inl ((hAE 1).mpr (Or.inl rfl)))
      rcases h1CD with h1C | h1D
      · left
        cases hCc.2 with
        | star h0' _ => exact False.elim (h0nC h0')
        | extra hCE => intro x; rw [hAE x, hCE x]
        | block m hm hCB => have := (hCB 1).mp h1C; omega
      · right
        cases hDc.2 with
        | star h0' _ => exact False.elim (h0nD h0')
        | extra hDE => intro x; rw [hAE x, hDE x]
        | block m hm hDB => have := (hDB 1).mp h1D; omega
    | block j hj hAB =>
      have ha1CD : mem3 a1 c1 c2 c3 ∨ mem3 a1 d1 d2 d3 := (hu a1).mp (Or.inl (Or.inl rfl))
      have ha1j : a1 / 3 = j := (hAB a1).mp (Or.inl rfl)
      have ha2CD : mem3 a2 c1 c2 c3 ∨ mem3 a2 d1 d2 d3 := (hu a2).mp (Or.inl (Or.inr (Or.inl rfl)))
      have ha2j : a2 / 3 = j := (hAB a2).mp (Or.inr (Or.inl rfl))
      rcases ha1CD with ha1C | ha1D
      · cases hCc.2 with
        | star h0' _ => exact False.elim (h0nC h0')
        | extra hCE =>
          have ha1_3 : a1 = 3 := by have := (hCE a1).mp ha1C; omega
          have hj1 : j = 1 := by omega
          have ha2nC : ¬ mem3 a2 c1 c2 c3 := by
            intro h; have := (hCE a2).mp h; have := hAc.1.1; omega
          have ha2D : mem3 a2 d1 d2 d3 := ha2CD.resolve_left ha2nC
          right
          cases hDc.2 with
          | star h0' _ => exact False.elim (h0nD h0')
          | extra hDE => have := (hDE a2).mp ha2D; have := hAc.1.1; omega
          | block m hm hDB =>
            have hm1 : m = 1 := by have := (hDB a2).mp ha2D; omega
            subst hj1; subst hm1; intro x; rw [hAB x, hDB x]
        | block m hm hCB =>
          left
          have hjm : j = m := by have := (hCB a1).mp ha1C; omega
          subst hjm; intro x; rw [hAB x, hCB x]
      · cases hDc.2 with
        | star h0' _ => exact False.elim (h0nD h0')
        | extra hDE =>
          have ha1_3 : a1 = 3 := by have := (hDE a1).mp ha1D; omega
          have hj1 : j = 1 := by omega
          have ha2nD : ¬ mem3 a2 d1 d2 d3 := by
            intro h; have := (hDE a2).mp h; have := hAc.1.1; omega
          have ha2C : mem3 a2 c1 c2 c3 := ha2CD.resolve_right ha2nD
          left
          cases hCc.2 with
          | star h0' _ => exact False.elim (h0nC h0')
          | extra hCE => have := (hCE a2).mp ha2C; have := hAc.1.1; omega
          | block m hm hCB =>
            have hm1 : m = 1 := by have := (hCB a2).mp ha2C; omega
            subst hj1; subst hm1; intro x; rw [hAB x, hCB x]
        | block m hm hDB =>
          right
          have hjm : j = m := by have := (hDB a1).mp ha1D; omega
          subst hjm; intro x; rw [hAB x, hDB x]

theorem witnessV'_len (k : Nat) (hk : 1 ≤ k) : (witnessV' k).length = 3 * k - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ r =>
      simp only [witnessV', List.length_cons]
      have := ih (by omega)
      omega

theorem witnessV'_bounds (k : Nat) : ∀ x ∈ witnessV' k, 1 ≤ x ∧ x < 3 * k := by
  induction k with
  | zero => intro x hx; cases hx
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx; simp only [witnessV', List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    | succ r =>
      intro x hx
      simp only [witnessV', List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hmem
      · omega
      · omega
      · omega
      · have := ih x hmem; omega

theorem witnessV'_nodup (k : Nat) : (witnessV' k).Nodup := by
  induction k with
  | zero => simp [witnessV']
  | succ m ih =>
    cases m with
    | zero => simp [witnessV']
    | succ r =>
      simp only [witnessV', List.nodup_cons, List.mem_cons, not_or]
      have hb := witnessV'_bounds (r + 1)
      refine ⟨⟨by omega, by omega, fun h => by have := hb _ h; omega⟩,
              ⟨by omega, fun h => by have := hb _ h; omega⟩,
              fun h => by have := hb _ h; omega, ih⟩

theorem witnessV'_zero_not_mem (k : Nat) : 0 ∉ witnessV' k := by
  intro h; have := witnessV'_bounds k 0 h; omega

theorem witnessV'_M_eq_pair12 (k : Nat) (x y : Nat)
    (hx : x ∈ witnessV' k) (hy : y ∈ witnessV' k) :
    isM 0 (d1Witness k) x y = isPair12 x y := by
  have hxb := witnessV'_bounds k x hx
  have hyb := witnessV'_bounds k y hy
  have h0x : (0 != x) = true := bne_iff_ne.mpr (by omega)
  have h0y : (0 != y) = true := bne_iff_ne.mpr (by omega)
  have h0lt : decide (0 < 3 * k) = true := decide_eq_true (by omega)
  have hxlt : decide (x < 3 * k) = true := decide_eq_true hxb.2
  have hylt : decide (y < 3 * k) = true := decide_eq_true hyb.2
  have hx0 : (x == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hy0 : (y == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h0ex : isExtra123 0 x y = false := by simp [isExtra123]
  have h0bl : isBlockEdge 0 x y = false := by simp [isBlockEdge]
  have h0st : isStarEdge 0 x y = !isPair12 x y := by
    simp [isStarEdge, hx0, hy0]
  unfold isM d1Witness
  rw [h0x, h0y, h0lt, hxlt, hylt, h0st, h0ex, h0bl]
  by_cases hxy : x = y
  · subst hxy
    have hp : isPair12 x x = false := by
      unfold isPair12; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    simp [hp]
  · have hne : (x != y) = true := bne_iff_ne.mpr hxy
    simp [hne]

theorem witnessV'_M_count (k : Nat) (hk : 1 ≤ k) :
    countPairs (witnessV' k) (witnessV' k) (isM 0 (d1Witness k)) = 2 := by
  have hcongr : countPairs (witnessV' k) (witnessV' k) (isM 0 (d1Witness k)) =
      countPairs (witnessV' k) (witnessV' k) isPair12 := by
    unfold countPairs
    congr 1; apply List.map_congr_left; intro x hx
    congr 1; apply List.filter_congr; intro y hy
    exact witnessV'_M_eq_pair12 k x y hx hy
  rw [hcongr]
  have hfilt : ∀ m : Nat, 1 ≤ m → ∀ x : Nat,
      ((witnessV' m).filter (fun y => isPair12 x y)).length =
      if x = 1 ∨ x = 2 then 1 else 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro x
        simp only [witnessV', List.filter_cons, List.filter_nil]
        unfold isPair12
        by_cases h1 : x = 1
        · subst h1; rfl
        · by_cases h2 : x = 2
          · subst h2; rfl
          · have e1 : (x == 1) = false := beq_eq_false_iff_ne.mpr h1
            have e2 : (x == 2) = false := beq_eq_false_iff_ne.mpr h2
            simp [e1, e2, h1, h2]
      | succ q =>
        intro x
        simp only [witnessV', List.filter_cons]
        have f0 : isPair12 x (3 * (q + 1)) = false := by
          unfold isPair12; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        have f1 : isPair12 x (3 * (q + 1) + 1) = false := by
          unfold isPair12; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        have f2 : isPair12 x (3 * (q + 1) + 2) = false := by
          unfold isPair12; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        rw [f0, f1, f2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) x
  have hsum : ∀ m : Nat, 1 ≤ m →
      ((witnessV' m).map (fun x => if x = 1 ∨ x = 2 then 1 else 0)).sum = 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => rfl
      | succ q =>
        simp only [witnessV', List.map_cons, List.sum_cons]
        have n0 : ¬ (3 * (q + 1) = 1 ∨ 3 * (q + 1) = 2) := by omega
        have n1 : ¬ (3 * (q + 1) + 1 = 1 ∨ 3 * (q + 1) + 1 = 2) := by omega
        have n2 : ¬ (3 * (q + 1) + 2 = 1 ∨ 3 * (q + 1) + 2 = 2) := by omega
        simp only [n0, n1, n2, ↓reduceIte, Nat.zero_add]
        exact ih (by omega)
  unfold countPairs
  have hmap : (witnessV' k).map (fun x => ((witnessV' k).filter (fun y => isPair12 x y)).length) =
      (witnessV' k).map (fun x => if x = 1 ∨ x = 2 then 1 else 0) := by
    apply List.map_congr_left; intro x _; exact hfilt k hk x
  rw [hmap]
  exact hsum k hk

theorem countTriples_witness (k : Nat) (hk : 2 ≤ k) :
    countTriples (witnessV' k) (witnessV' k) (witnessV' k) (d1Witness k) = 6 * k := by
  have hrec : ∀ m : Nat, 2 ≤ m →
      countTriples (witnessV' (m + 1)) (witnessV' (m + 1)) (witnessV' (m + 1)) (d1Witness (m + 1)) =
      6 + countTriples (witnessV' m) (witnessV' m) (witnessV' m) (d1Witness m) := by
    intro m hm
    have h_old : ∀ a b c : Nat,
        a ∈ witnessV' m → b ∈ witnessV' m → c ∈ witnessV' m →
        d1Witness (m + 1) a b c = d1Witness m a b c := by
      intro a b c ha hb hc
      have hab := witnessV'_bounds m a ha
      have hbb := witnessV'_bounds m b hb
      have hcb := witnessV'_bounds m c hc
      unfold d1Witness
      rw [decide_eq_true (show a < 3 * (m + 1) by omega),
          decide_eq_true (show b < 3 * (m + 1) by omega),
          decide_eq_true (show c < 3 * (m + 1) by omega),
          decide_eq_true hab.2, decide_eq_true hbb.2, decide_eq_true hcb.2]
    have h_new : ∀ a b c : Nat,
        a ∈ witnessV' (m + 1) → b ∈ witnessV' (m + 1) → c ∈ witnessV' (m + 1) →
        (3 * m ≤ a ∨ 3 * m ≤ b ∨ 3 * m ≤ c) →
        d1Witness (m + 1) a b c =
          ((a != b) && (a != c) && (b != c) &&
           decide (3 * m ≤ a) && decide (3 * m ≤ b) && decide (3 * m ≤ c)) := by
      intro a b c ha hb hc hge
      have hab := witnessV'_bounds (m + 1) a ha
      have hbb := witnessV'_bounds (m + 1) b hb
      have hcb := witnessV'_bounds (m + 1) c hc
      apply Bool.eq_iff_iff.mpr
      unfold d1Witness isStarEdge isExtra123 isBlockEdge
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq]
      omega
    have hV_step : witnessV' (m + 1) = (3 * m) :: (3 * m + 1) :: (3 * m + 2) :: witnessV' m := by
      cases m with
      | zero => omega
      | succ r => rfl
    have hmem_old : ∀ x, x ∈ witnessV' m → x ∈ witnessV' (m + 1) := by
      intro x hx; rw [hV_step]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have hfilt_old : ∀ a b : Nat, a ∈ witnessV' m → b ∈ witnessV' m →
        ((witnessV' (m + 1)).filter (fun c => d1Witness (m + 1) a b c)).length =
        ((witnessV' m).filter (fun c => d1Witness m a b c)).length := by
      intro a b ha hb
      have hab := witnessV'_bounds m a ha
      have hfalse : ∀ c : Nat, c = 3 * m ∨ c = 3 * m + 1 ∨ c = 3 * m + 2 →
          d1Witness (m + 1) a b c = false := by
        intro c hc
        have hc_in : c ∈ witnessV' (m + 1) := by
          rw [hV_step]; rcases hc with rfl | rfl | rfl <;> simp
        rw [h_new a b c (hmem_old a ha) (hmem_old b hb) hc_in (Or.inr (Or.inr (by omega)))]
        have : decide (3 * m ≤ a) = false := decide_eq_false (by omega)
        simp [this]
      rw [hV_step]
      simp only [List.filter_cons, hfalse _ (Or.inl rfl), hfalse _ (Or.inr (Or.inl rfl)),
        hfalse _ (Or.inr (Or.inr rfl)), Bool.false_eq_true, ↓reduceIte]
      congr 1; apply List.filter_congr
      intro c hc; exact h_old a b c ha hb hc
    have hcp_old : ∀ a : Nat, a ∈ witnessV' m →
        countPairs (witnessV' (m + 1)) (witnessV' (m + 1)) (fun b c => d1Witness (m + 1) a b c) =
        countPairs (witnessV' m) (witnessV' m) (fun b c => d1Witness m a b c) := by
      intro a ha
      have hab := witnessV'_bounds m a ha
      have hzero_new : ∀ b : Nat, b = 3 * m ∨ b = 3 * m + 1 ∨ b = 3 * m + 2 →
          ((witnessV' (m + 1)).filter (fun c => d1Witness (m + 1) a b c)).length = 0 := by
        intro b hb
        have hb_in : b ∈ witnessV' (m + 1) := by
          rw [hV_step]; rcases hb with rfl | rfl | rfl <;> simp
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c hc
        rw [h_new a b c (hmem_old a ha) hb_in hc (Or.inr (Or.inl (by omega)))]
        have : decide (3 * m ≤ a) = false := decide_eq_false (by omega)
        simp [this]
      have hstep : countPairs (witnessV' (m + 1)) (witnessV' (m + 1)) (fun b c => d1Witness (m + 1) a b c) =
          countPairs ((3 * m) :: (3 * m + 1) :: (3 * m + 2) :: witnessV' m) (witnessV' (m + 1))
            (fun b c => d1Witness (m + 1) a b c) := by
        congr 1
      rw [hstep]; unfold countPairs
      simp only [List.map_cons, List.sum_cons,
        hzero_new _ (Or.inl rfl), hzero_new _ (Or.inr (Or.inl rfl)),
        hzero_new _ (Or.inr (Or.inr rfl)), Nat.zero_add]
      congr 1; apply List.map_congr_left
      intro b hb; exact hfilt_old a b ha hb
    have hcp_new : ∀ a : Nat, a = 3 * m ∨ a = 3 * m + 1 ∨ a = 3 * m + 2 →
        countPairs (witnessV' (m + 1)) (witnessV' (m + 1)) (fun b c => d1Witness (m + 1) a b c) = 2 := by
      intro a ha
      have ha_in : a ∈ witnessV' (m + 1) := by
        rw [hV_step]; rcases ha with rfl | rfl | rfl <;> simp
      have hfilt_c : ∀ b : Nat, b ∈ witnessV' (m + 1) →
          ((witnessV' (m + 1)).filter (fun c => d1Witness (m + 1) a b c)).length =
          if 3 * m ≤ b ∧ a ≠ b then 1 else 0 := by
        intro b hb
        have hold0 : ((witnessV' m).filter (fun c => d1Witness (m + 1) a b c)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc
          have hcb := witnessV'_bounds m c hc
          rw [h_new a b c ha_in hb (hmem_old c hc) (Or.inl (by omega))]
          have : decide (3 * m ≤ c) = false := decide_eq_false (by omega)
          simp [this]
        have h30 : d1Witness (m + 1) a b (3 * m) =
            ((a != b) && (a != 3 * m) && (b != 3 * m) && decide (3 * m ≤ b)) := by
          have hc_in : 3 * m ∈ witnessV' (m + 1) := by rw [hV_step]; simp
          rw [h_new a b (3 * m) ha_in hb hc_in (Or.inl (by omega))]
          simp [decide_eq_true (show 3 * m ≤ a by omega)]
        have h31 : d1Witness (m + 1) a b (3 * m + 1) =
            ((a != b) && (a != 3 * m + 1) && (b != 3 * m + 1) && decide (3 * m ≤ b)) := by
          have hc_in : 3 * m + 1 ∈ witnessV' (m + 1) := by rw [hV_step]; simp
          rw [h_new a b (3 * m + 1) ha_in hb hc_in (Or.inl (by omega))]
          simp [decide_eq_true (show 3 * m ≤ a by omega)]
        have h32 : d1Witness (m + 1) a b (3 * m + 2) =
            ((a != b) && (a != 3 * m + 2) && (b != 3 * m + 2) && decide (3 * m ≤ b)) := by
          have hc_in : 3 * m + 2 ∈ witnessV' (m + 1) := by rw [hV_step]; simp
          rw [h_new a b (3 * m + 2) ha_in hb hc_in (Or.inl (by omega))]
          simp [decide_eq_true (show 3 * m ≤ a by omega)]
        have hbb := witnessV'_bounds (m + 1) b hb
        rw [hV_step]
        simp only [List.filter_cons, h30, h31, h32]
        by_cases hbm : 3 * m ≤ b
        · have hcasesb : b = 3 * m ∨ b = 3 * m + 1 ∨ b = 3 * m + 2 := by omega
          rcases ha with rfl | rfl | rfl <;> rcases hcasesb with rfl | rfl | rfl <;>
            simp [hold0]
        · simp [hold0, hbm]
      have hold_sum0 : ((witnessV' m).map (fun b =>
          ((witnessV' (m + 1)).filter (fun c => d1Witness (m + 1) a b c)).length)).sum = 0 := by
        have hzero : ∀ (xs : List Nat) (f : Nat → Nat), (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
          intro xs f hf
          induction xs with
          | nil => rfl
          | cons u us ih =>
            simp only [List.map_cons, List.sum_cons, hf u List.mem_cons_self,
              ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
        apply hzero
        intro b hb
        have hbb := witnessV'_bounds m b hb
        rw [hfilt_c b (hmem_old b hb)]; simp [show ¬ (3 * m ≤ b) by omega]
      have h30 := hfilt_c (3 * m) (by rw [hV_step]; simp)
      have h31 := hfilt_c (3 * m + 1) (by rw [hV_step]; simp)
      have h32 := hfilt_c (3 * m + 2) (by rw [hV_step]; simp)
      have hstep : countPairs (witnessV' (m + 1)) (witnessV' (m + 1)) (fun b c => d1Witness (m + 1) a b c) =
          countPairs ((3 * m) :: (3 * m + 1) :: (3 * m + 2) :: witnessV' m) (witnessV' (m + 1))
            (fun b c => d1Witness (m + 1) a b c) := by
        congr 1
      rw [hstep]; unfold countPairs
      simp only [List.map_cons, List.sum_cons]
      rw [h30, h31, h32, hold_sum0]
      rcases ha with rfl | rfl | rfl <;> simp
    have hstep : countTriples (witnessV' (m + 1)) (witnessV' (m + 1)) (witnessV' (m + 1)) (d1Witness (m + 1)) =
        countTriples ((3 * m) :: (3 * m + 1) :: (3 * m + 2) :: witnessV' m)
          (witnessV' (m + 1)) (witnessV' (m + 1)) (d1Witness (m + 1)) := by
      congr 1
    rw [hstep]; unfold countTriples
    simp only [List.map_cons, List.sum_cons]
    have h30 := hcp_new _ (Or.inl rfl)
    have h31 := hcp_new _ (Or.inr (Or.inl rfl))
    have h32 := hcp_new _ (Or.inr (Or.inr rfl))
    rw [h30, h31, h32]
    have hmap : (witnessV' m).map (fun a =>
        countPairs (witnessV' (m + 1)) (witnessV' (m + 1)) (fun b c => d1Witness (m + 1) a b c)) =
        (witnessV' m).map (fun a =>
        countPairs (witnessV' m) (witnessV' m) (fun b c => d1Witness m a b c)) := by
      apply List.map_congr_left
      intro a ha; exact hcp_old a ha
    rw [hmap]
    omega
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; rfl
    · have hm2 : 2 ≤ m := by omega
      rw [hrec m hm2, ih hm2]; omega

theorem countPairs_L_plus_M (A : List Nat) (hnd : A.Nodup) (v0 : Nat)
    (inF : Nat → Nat → Nat → Bool) :
    countPairs A A (isL v0 inF) + countPairs A A (isM v0 inF) = A.length * (A.length - 1) := by
  have hsum_add : ∀ (f g : Nat → Nat) (xs : List Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro f g xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hfilt_split : ∀ (p q : Nat → Bool) (xs : List Nat),
      (xs.filter (fun y => p y && q y)).length +
      (xs.filter (fun y => p y && !q y)).length = (xs.filter p).length := by
    intro p q xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp [ih] <;> omega
  have hne_len : ∀ (xs : List Nat) (a : Nat), xs.Nodup → a ∈ xs →
      (xs.filter (fun y => a != y)).length + 1 = xs.length := by
    intro xs a hnd' ha
    induction xs with
    | nil => cases ha
    | cons b bs ih =>
      rw [List.nodup_cons] at hnd'
      simp only [List.filter_cons, List.length_cons]
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hall : bs.filter (fun y => a != y) = bs := by
          rw [List.filter_eq_self]; intro y hy; simp only [bne_iff_ne]
          intro h; exact hnd'.1 (h ▸ hy)
        rw [hall]
      · have hne : (a != b) = true := bne_iff_ne.mpr (fun h => hnd'.1 (h ▸ ha'))
        rw [hne]; simp only [↓reduceIte, List.length_cons]
        have := ih hnd'.2 ha'; omega
  have hconst : ∀ (c : Nat) (xs : List Nat), (xs.map (fun _ => c)).sum = xs.length * c := by
    intro c xs
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul]; omega
  unfold countPairs isL isM
  rw [← hsum_add]
  have hcongr : A.map (fun x =>
      (A.filter (fun y => (x != y) && inF v0 x y)).length +
      (A.filter (fun y => (x != y) && !inF v0 x y)).length) =
      A.map (fun _ => A.length - 1) := by
    apply List.map_congr_left
    intro x hx
    rw [hfilt_split (fun y => x != y) (fun y => inF v0 x y) A]
    have := hne_len A x hnd hx; omega
  rw [hcongr, hconst]

/-- Constructive d = 1 Boundary Sharpness Theorem (n = 3k, k >= 2):
    For EVERY k >= 2, (witnessV' k, v0 = 0, d1Witness k) is a genuine finite 3-uniform
    E643-free hypergraph on n = 3k vertices with EXACTLY d = 1 missing link pair
    and EXACTLY |F| = S(3k) = C(3k - 1, 2) + (k - 1) edges. -/
theorem theorem30_d1_boundary_witness (k : Nat) (hk : 2 ≤ k) :
    let V' := witnessV' k
    let inF := d1Witness k
    V'.Nodup ∧
    0 ∉ V' ∧
    V'.length + 1 = 3 * k ∧
    Graph3 inF ∧
    E643Free inF ∧
    countPairs V' V' (isM 0 inF) / 2 = 1 ∧
    countPairs V' V' (isL 0 inF) / 2 + countTriples V' V' V' inF / 6 =
      V'.length * (V'.length - 1) / 2 + V'.length / 3 := by
  intro V' inF
  have hlen : V'.length = 3 * k - 1 := witnessV'_len k (by omega)
  have hnd : V'.Nodup := witnessV'_nodup k
  have h0 : 0 ∉ V' := witnessV'_zero_not_mem k
  have hG : Graph3 inF := d1Witness_graph3 k
  have hF : E643Free inF := d1Witness_e643Free k
  have hM : countPairs V' V' (isM 0 inF) = 2 := witnessV'_M_count k (by omega)
  have hT : countTriples V' V' V' inF = 6 * k := countTriples_witness k hk
  have hLM : countPairs V' V' (isL 0 inF) + countPairs V' V' (isM 0 inF) =
      V'.length * (V'.length - 1) := countPairs_L_plus_M V' hnd 0 inF
  have hge2 : 2 ≤ V'.length * (V'.length - 1) := by
    have h1 : 5 ≤ V'.length := by omega
    have h2 : 4 ≤ V'.length - 1 := by omega
    exact Nat.le_trans (by omega) (Nat.le_trans (Nat.mul_le_mul_right 4 h1) (Nat.mul_le_mul_left V'.length h2))
  have heven : (V'.length * (V'.length - 1)) % 2 = 0 := by
    have hmod : V'.length % 2 = 0 ∨ V'.length % 2 = 1 := by omega
    rcases hmod with he | ho
    · have : ∃ q, V'.length = 2 * q := ⟨V'.length / 2, by omega⟩
      rcases this with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
    · have : ∃ q, V'.length - 1 = 2 * q := ⟨(V'.length - 1) / 2, by omega⟩
      rcases this with ⟨q, hq⟩; rw [Nat.mul_comm V'.length (V'.length - 1), hq, Nat.mul_assoc]; omega
  refine ⟨hnd, h0, by omega, hG, hF, by omega, ?_⟩
  omega

#print axioms theorem30_d1_boundary_witness

end AlpLab.E643.Teorem30.D1Witness
