-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Constructive 4-Step Rankin `k = 17` Lower Bound & `[3, 16]` Sub-Quarter Ghost Collapse

100% zero-Mathlib Lean 4.35.0 formalization of:
1. **Finite-Difference Polynomial Degree Calculus (`diff_mul_top`, `normSq_rigid`, `decode_deg`,
   `pfree_codes`):** Completely self-contained zero-Mathlib proofs of Rankin's degree-halving
   mechanism `PFree k (2*d) → PFree k d`.
2. **Constructive Zero-Mathlib Pigeonhole Translate Lifting (`rankin_pigeonhole_lift`):**
   Pure `List` double counting over `[0, M)^m × A` producing explicit `Nodup` sets `S` with
   `M^m * |A| ≤ 2 * Q * |S|`.
3. **4-Step Constructive Rankin `k = 17` Lower Bound (`rankin_k17_constructive`):**
   Iterates `d = 8 → 4 → 2 → 1` (`2 * d < 17`) from `A_0 = [0]`, proving that for EVERY
   `m ≥ 4`, there exists a 17-AP-free subset `S ⊆ [0, 2^q4)` with
   `2^q4 ≤ 2^(23 * m) * |S|` AND `m^5 ≤ 27 * q4` (exponent `1/5`, zero unproved axioms!).
4. **Discharged `¬ Large L 17` at Any Sub-Quarter Scale (`not_large_subquarter_17`):**
   Proves from first principles that ANY scale `L` satisfying `(Nat.log2 n)^9 < (L n + 1)^40`
   (exponent `9/40 > 1/5`, instantiated directly by `c0ldzy17/roth-subquarter`'s Lean-verified
   `s < 1/4` Roth upper bound!) CANNOT hold for `r_17(n)`.
5. **`[3, 16]` Adjacent-Length Ghost Collapse (`subquarter_ghost_collapse_3_16`):**
   Compresses the unnamed adjacent-ratio ghost from `[3, 4096]` (Kelley–Meka, `256×` wider),
   `[3, 512]` (Bloom–Sisask, `32×` wider), and `[3, 64]` (Raghavan, `4×` wider) down to
   **`j ∈ {3, 4, ..., 16}`** across arbitrarily large power windows `[y^(1/H), y]`!
-/

set_option autoImplicit false

namespace SubquarterGhost.Rankin17

/-! ## Section 1: Zero-Mathlib Binomial Coefficients & Finite-Difference Degree Calculus -/

@[expose] public def nCk : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nCk n k + nCk n (k + 1)

private theorem nCk_self : ∀ n : Nat, nCk n n = 1
  | 0 => rfl
  | n + 1 => by
      have hgt : ∀ a b : Nat, a < b → nCk a b = 0 := by
        intro a
        induction a with
        | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
        | succ a ih =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' => simp only [nCk, ih b' (by omega), ih (b' + 1) (by omega)]
      simp only [nCk, nCk_self n, hgt n (n + 1) (by omega)]

private theorem nCk_pos : ∀ {n k : Nat}, k ≤ n → 0 < nCk n k
  | 0, 0, _ => Nat.zero_lt_one
  | _ + 1, 0, _ => Nat.zero_lt_one
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
      simp only [nCk]
      have h1 := nCk_pos (n := n) (k := k) (by omega)
      omega

/-- `d`-th forward finite difference of `f : Nat → Int` at `i`. -/
@[expose] public def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, i => f i
  | d + 1, f, i => diff d f (i + 1) - diff d f i

/-- `Deg k d f` means `f` has degree `≤ d` on the window `[0, k)`. -/
@[expose] public def Deg (k d : Nat) (f : Nat → Int) : Prop :=
  ∀ i : Nat, i + d + 1 < k → diff (d + 1) f i = 0

private theorem diff_add (d : Nat) (f g : Nat → Int) (i : Nat) :
    diff d (fun t => f t + g t) i = diff d f i + diff d g i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [diff, ih]; omega

private theorem diff_smul (d : Nat) (c : Int) (f : Nat → Int) (i : Nat) :
    diff d (fun t => c * f t) i = c * diff d f i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [diff, ih, Int.mul_sub]

private theorem diff_congr {f g : Nat → Int} (d i : Nat)
    (h : ∀ j, i ≤ j → j ≤ i + d → f j = g j) : diff d f i = diff d g i := by
  induction d generalizing i with
  | zero => exact h i (Nat.le_refl _) (by omega)
  | succ d ih =>
      simp only [diff]
      rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega)),
          ih i (fun j h1 h2 => h j h1 (by omega))]

private theorem diff_shift (d : Nat) (f : Nat → Int) (i : Nat) :
    diff d (fun t => f (t + 1)) i = diff d f (i + 1) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [diff, ih]

private theorem diff_step (d : Nat) (f : Nat → Int) (i : Nat) :
    diff d (fun t => f (t + 1) - f t) i = diff (d + 1) f i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [diff, ih]

private theorem deg_top {k d : Nat} {f : Nat → Int} (h : Deg k d f) :
    ∀ i : Nat, i + d < k → diff d f i = diff d f 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have he := h i (by omega)
      simp only [diff] at he
      have := ih (by omega)
      omega

private theorem deg_const {k : Nat} {f : Nat → Int} (h : Deg k 0 f) (i : Nat) (hi : i < k) :
    f i = f 0 := deg_top h i (by omega)

private theorem deg_lower {k d : Nat} {f : Nat → Int} (h : Deg k (d + 1) f)
    (hz : diff (d + 1) f 0 = 0) : Deg k d f :=
  fun i hi => (deg_top h i (by omega)).trans hz

private theorem deg_restrict {k d : Nat} {f : Nat → Int} (h : Deg k d f) : Deg (k - 1) d f :=
  fun i hi => h i (by omega)

private theorem deg_shift {k d : Nat} {f : Nat → Int} (h : Deg k d f) :
    Deg (k - 1) d (fun t => f (t + 1)) := by
  intro i hi; rw [diff_shift]; exact h _ (by omega)

private theorem deg_step {k d : Nat} {f : Nat → Int} (h : Deg k (d + 1) f) :
    Deg (k - 1) d (fun t => f (t + 1) - f t) := by
  intro i hi; rw [diff_step]; exact h _ (by omega)

private theorem deg_ascend {k d : Nat} {f : Nat → Int} (h : Deg k d f) : Deg k (d + 1) f := by
  intro i hi
  change diff (d + 1) f (i + 1) - diff (d + 1) f i = 0
  rw [h (i + 1) (by omega), h i (by omega)]
  rfl

private theorem deg_of_const {k : Nat} {f : Nat → Int} (h : ∀ i < k, f i = f 0) :
    ∀ d : Nat, Deg k d f
  | 0 => fun i hi => by
      change f (i + 1) - f i = 0
      rw [h (i + 1) (by omega), h i (by omega)]; omega
  | d + 1 => deg_ascend (deg_of_const h d)

private theorem diff_mul_step (d : Nat) (f g : Nat → Int) (i : Nat) :
    diff (d + 1) (fun t => f t * g t) i =
      diff d (fun t => (f (t + 1) - f t) * g (t + 1)) i +
      diff d (fun t => f t * (g (t + 1) - g t)) i := by
  rw [← diff_step, ← diff_add]
  apply diff_congr d i
  intro t _ _
  rw [Int.sub_mul, Int.mul_sub]; omega

/-- Exact binomial top-difference rule for products (zero-Mathlib!). -/
public theorem diff_mul_top_aux :
    ∀ (s k p q : Nat) (f g : Nat → Int), p + q = s →
      Deg k p f → Deg k q g →
      ∀ i : Nat, i + (p + q) < k →
        diff (p + q) (fun t => f t * g t) i =
          ((nCk (p + q) p : Nat) : Int) * diff p f 0 * diff q g 0
  | s, k, p, q, f, g, hs, hf, hg, i, hi => by
      cases p with
      | zero =>
          simp only [Nat.zero_add, nCk, Int.ofNat_one, Int.one_mul]
          have hc := diff_congr (f := fun t => f t * g t) (g := fun t => f 0 * g t)
            q i (fun t _ hu => by rw [deg_const hf t (by omega)])
          rw [hc, diff_smul, deg_top hg i (by omega)]; rfl
      | succ p =>
          cases q with
          | zero =>
              simp only [Nat.add_zero, nCk_self, Int.ofNat_one, Int.one_mul]
              have hc := diff_congr (f := fun t => f t * g t) (g := fun t => g 0 * f t)
                (p + 1) i (fun t _ hu => by rw [deg_const hg t (by omega), Int.mul_comm])
              rw [hc, diff_smul, deg_top hf i (by omega), Int.mul_comm]; rfl
          | succ q =>
              cases s with
              | zero => omega
              | succ s' =>
                  have h1 := diff_mul_top_aux s' (k - 1) p (q + 1)
                    (fun t => f (t + 1) - f t) (fun t => g (t + 1))
                    (by omega) (deg_step hf) (deg_shift hg) i (by omega)
                  have h2 := diff_mul_top_aux s' (k - 1) (p + 1) q
                    f (fun t => g (t + 1) - g t)
                    (by omega) (deg_restrict hf) (deg_step hg) i (by omega)
                  have hpq1 : p + (q + 1) = p + 1 + q := by omega
                  rw [hpq1, diff_step, diff_shift, deg_top hg 1 (by omega)] at h1
                  rw [diff_step] at h2
                  have hstep : p + 1 + (q + 1) = (p + 1 + q) + 1 := by omega
                  rw [hstep, diff_mul_step, h1, h2]
                  have hpas : nCk (p + 1 + q + 1) (p + 1) =
                      nCk (p + 1 + q) p + nCk (p + 1 + q) (p + 1) := by
                    simp only [nCk]
                  rw [hpas, Int.natCast_add, Int.add_mul, Int.add_mul]

private theorem deg_mul {k p q : Nat} {f g : Nat → Int} (hf : Deg k p f) (hg : Deg k q g) :
    Deg k (p + q) (fun t => f t * g t) := by
  intro i hi
  simp only [diff]
  rw [diff_mul_top_aux (p + q) k p q f g rfl hf hg (i + 1) (by omega),
      diff_mul_top_aux (p + q) k p q f g rfl hf hg i (by omega)]
  omega

/-- Sum `∑_{j=0}^{m-1} F j` over `Nat`. -/
@[expose] public def sumInt (F : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumInt F m + F m

private theorem diff_sumInt (d m : Nat) (F : Nat → Nat → Int) (i : Nat) :
    diff d (fun t => sumInt (fun j => F j t) m) i = sumInt (fun j => diff d (F j) i) m := by
  induction m with
  | zero =>
      induction d generalizing i with
      | zero => rfl
      | succ d ih =>
          change diff d (fun t => sumInt (fun j => F j t) 0) (i + 1) -
                 diff d (fun t => sumInt (fun j => F j t) 0) i = 0
          rw [ih (i + 1), ih i]; rfl
  | succ m ih =>
      simp only [sumInt]
      rw [diff_add, ih]

private theorem sumInt_eq_zero {m : Nat} {F : Nat → Int} (h : ∀ j < m, F j = 0) :
    sumInt F m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumInt, ih (fun j hj => h j (by omega)), h m (by omega)]; omega

private theorem sumInt_nonneg_zero {m : Nat} {F : Nat → Int}
    (hnn : ∀ j < m, 0 ≤ F j) (hsum : sumInt F m = 0) :
    ∀ j < m, F j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
      simp only [sumInt] at hsum
      have hrest_nn : ∀ n ≤ m, 0 ≤ sumInt F n := by
        intro n
        induction n with
        | zero => intro _; exact Int.le_refl 0
        | succ n ihn =>
            intro hn
            simp only [sumInt]
            have := ihn (by omega)
            have := hnn n (by omega)
            omega
      have h1 := hrest_nn m (Nat.le_refl m)
      have h2 := hnn m (by omega)
      have hm0 : F m = 0 := by omega
      have hprev0 : sumInt F m = 0 := by omega
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact hm0
      · exact ih (fun i hi => hnn i (by omega)) hprev0 j (by omega)

@[expose] public def normSqInt (m : Nat) (x : Nat → Nat → Int) (t : Nat) : Int :=
  sumInt (fun j => x j t * x j t) m

private theorem normSq_rigid {k d m : Nat} {x : Nat → Nat → Int}
    (h : ∀ j < m, Deg k d (x j)) (hk : 2 * d < k)
    (hz : ∀ i < k, normSqInt m x i = normSqInt m x 0) :
    ∀ j < m, ∀ i < k, x j i = x j 0 := by
  induction d with
  | zero => exact fun j hj => deg_const (h j hj)
  | succ d ih =>
      have hlower : ∀ j < m, Deg k d (x j) := by
        have he := deg_of_const hz (2 * d + 1) 0 (by omega)
        have hdeg2 : 2 * d + 1 + 1 = (d + 1) + (d + 1) := by omega
        rw [hdeg2] at he
        unfold normSqInt at he
        rw [diff_sumInt] at he
        have hterm : ∀ j < m,
            diff ((d + 1) + (d + 1)) (fun t => x j t * x j t) 0 =
              ((nCk ((d + 1) + (d + 1)) (d + 1) : Nat) : Int) * diff (d + 1) (x j) 0 * diff (d + 1) (x j) 0 :=
          fun j hj => diff_mul_top_aux ((d + 1) + (d + 1)) k (d + 1) (d + 1) (x j) (x j) rfl
            (h j hj) (h j hj) 0 (by omega)
        have hnn : ∀ j < m, 0 ≤ diff ((d + 1) + (d + 1)) (fun t => x j t * x j t) 0 := by
          intro j hj
          rw [hterm j hj]
          have hc : 0 < ((nCk ((d + 1) + (d + 1)) (d + 1) : Nat) : Int) := by
            have := nCk_pos (n := (d + 1) + (d + 1)) (k := d + 1) (by omega); omega
          have hsq : 0 ≤ diff (d + 1) (x j) 0 * diff (d + 1) (x j) 0 := by
            by_cases h0 : 0 ≤ diff (d + 1) (x j) 0
            · exact Int.mul_nonneg h0 h0
            · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          rw [Int.mul_assoc]
          exact Int.mul_nonneg (by omega) hsq
        have hall0 := sumInt_nonneg_zero hnn he
        intro j hj
        apply deg_lower (h j hj)
        have hj0 := hall0 j hj
        rw [hterm j hj, Int.mul_assoc] at hj0
        have hc : 0 < ((nCk ((d + 1) + (d + 1)) (d + 1) : Nat) : Int) := by
          have := nCk_pos (n := (d + 1) + (d + 1)) (k := d + 1) (by omega); omega
        have hsq0 : diff (d + 1) (x j) 0 * diff (d + 1) (x j) 0 = 0 := by
          rcases Int.mul_eq_zero.mp hj0 with h1 | h2
          · omega
          · exact h2
        rcases Int.mul_eq_zero.mp hsq0 with h1 | h1 <;> exact h1
      exact ih hlower (by omega)

/-! ## Section 2: Zero-Mathlib Radix Encoding, Degree Decoding & Pigeonhole Lifting -/

@[expose] public def encodeList (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * encodeList B xs

@[expose] public def sqNormList : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sqNormList xs

private theorem encodeList_lt {B M : Nat} (hMB : M ≤ B) :
    ∀ (v : List Nat), (∀ x ∈ v, x < M) → encodeList B v < B ^ v.length
  | [], _ => Nat.zero_lt_one
  | x :: xs, hv => by
      have hx : x < M := hv x (List.Mem.head xs)
      have hxs := encodeList_lt hMB xs (fun y hy => hv y (List.Mem.tail x hy))
      simp only [encodeList, List.length_cons, Nat.pow_succ]
      have hmul : B * encodeList B xs + B ≤ B * B ^ xs.length := by
        have := Nat.mul_le_mul_left B hxs
        rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this; exact this
      have hcomm : B * B ^ xs.length = B ^ xs.length * B := Nat.mul_comm _ _
      omega

private theorem encodeList_inj {B M : Nat} (hMB : M ≤ B) :
    ∀ {v w : List Nat}, v.length = w.length →
      (∀ x ∈ v, x < M) → (∀ x ∈ w, x < M) →
      encodeList B v = encodeList B w → v = w
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hv, hw, heq => by
      have hx : x < B := Nat.lt_of_lt_of_le (hv x (List.Mem.head xs)) hMB
      have hy : y < B := Nat.lt_of_lt_of_le (hw y (List.Mem.head ys)) hMB
      simp only [encodeList] at heq
      have hxy : x = y := by
        have h1 := congrArg (· % B) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
        exact h1
      subst hxy
      have htail : encodeList B xs = encodeList B ys := by
        have hBpos : 0 < B := by omega
        exact Nat.eq_of_mul_eq_mul_left hBpos (by omega)
      simp only [List.length_cons] at hlen
      exact congrArg (x :: ·) (encodeList_inj hMB (by omega)
        (fun a ha => hv a (List.Mem.tail x ha))
        (fun a ha => hw a (List.Mem.tail x ha)) htail)

private theorem sqNormList_le {M : Nat} :
    ∀ (v : List Nat), (∀ x ∈ v, x < M) → sqNormList v ≤ v.length * M ^ 2
  | [], _ => by simp [sqNormList]
  | x :: xs, hv => by
      have hx : x < M := hv x (List.Mem.head xs)
      have hx2 : x * x ≤ M ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hx)
      have hxs := sqNormList_le xs (fun y hy => hv y (List.Mem.tail x hy))
      simp only [sqNormList, List.length_cons, Nat.succ_mul]
      omega

private theorem digit_bounds (M : Nat) (f : Nat → Nat) (hf : ∀ t, f t < M) :
    ∀ (n i : Nat), -(((2 ^ n * M : Nat) : Int)) < diff n (fun t => (f t : Int)) i ∧
      diff n (fun t => (f t : Int)) i < ((2 ^ n * M : Nat) : Int)
  | 0, i => by
      have := hf i; simp only [diff, Nat.pow_zero, Nat.one_mul]; omega
  | n + 1, i => by
      have h1 := digit_bounds M f hf n i
      have h2 := digit_bounds M f hf n (i + 1)
      have he : 2 ^ (n + 1) * M = 2 ^ n * M + 2 ^ n * M := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 M, ← Nat.mul_assoc]; omega
      simp only [diff, he, Int.natCast_add]; omega

private theorem radix_zero {B : Nat} (hB : 0 < B) {a b : Int}
    (hl : -(B : Int) < a) (hu : a < (B : Int)) (h : a + (B : Int) * b = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp at h; exact ⟨h, rfl⟩
  · by_cases hpos : 0 < b
    · have : (B : Int) * 1 ≤ (B : Int) * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (B : Int) * b ≤ (B : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

private theorem nth_encodeList_eq (B : Nat) :
    ∀ (m : Nat) (v : List Nat), v.length = m →
      (encodeList B v : Int) =
        match m, v with
        | 0, _ => 0
        | _ + 1, x :: xs => (x : Int) + (B : Int) * (encodeList B xs : Int)
        | _ + 1, [] => 0
  | 0, [], _ => rfl
  | _ + 1, _ :: _, _ => by simp [encodeList]

private theorem decode_deg {k d B M : Nat} (hB : 2 ^ (d + 1) * M ≤ B) (hM : 0 < M) :
    ∀ (m : Nat) (y : Nat → List Nat),
      (∀ t, (y t).length = m ∧ ∀ x ∈ y t, x < M) →
      Deg k d (fun t => (encodeList B (y t) : Int)) →
      ∀ j < m, Deg k d (fun t => ((y t).getD j 0 : Int))
  | 0, _, _, _, j, hj => by omega
  | m + 1, y, hy, hdeg, j, hj => by
      have hBpos : 0 < B := by
        have := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := d + 1)) hM; omega
      let headY (t : Nat) : Nat := (y t).getD 0 0
      let tailY (t : Nat) : List Nat := (y t).tail
      have hsplit : ∀ t, y t = headY t :: tailY t := by
        intro t
        cases hyt : y t with
        | nil => have := (hy t).1; rw [hyt] at this; simp at this
        | cons a as => simp [headY, tailY, hyt]
      have hhead_lt : ∀ t, headY t < M := by
        intro t; have := (hy t).2 (headY t) (by rw [hsplit t]; exact List.Mem.head _)
        exact this
      have htail_ok : ∀ t, (tailY t).length = m ∧ ∀ x ∈ tailY t, x < M := by
        intro t
        have hlen := (hy t).1; rw [hsplit t, List.length_cons] at hlen
        refine ⟨by omega, fun x hx => (hy t).2 x (by rw [hsplit t]; exact List.Mem.tail _ hx)⟩
      have hboth : ∀ i, i + d + 1 < k →
          diff (d + 1) (fun t => (headY t : Int)) i = 0 ∧
          diff (d + 1) (fun t => (encodeList B (tailY t) : Int)) i = 0 := by
        intro i hi
        have he := hdeg i hi
        have hfun : (fun t => (encodeList B (y t) : Int)) =
            (fun t => (headY t : Int) + (B : Int) * (encodeList B (tailY t) : Int)) := by
          funext t; rw [hsplit t]; simp [encodeList]
        rw [hfun, diff_add, diff_smul] at he
        have hdb := digit_bounds M headY hhead_lt (d + 1) i
        exact radix_zero hBpos (by omega) (by omega) he
      cases j with
      | zero => exact fun i hi => (hboth i hi).1
      | succ j' =>
          have htail_deg : Deg k d (fun t => (encodeList B (tailY t) : Int)) :=
            fun i hi => (hboth i hi).2
          have hrec := decode_deg hB hM m tailY htail_ok htail_deg j' (by omega)
          intro i hi
          have hcongr : (fun t => ((y t).getD (j' + 1) 0 : Int)) =
              (fun t => ((tailY t).getD j' 0 : Int)) := by
            funext t; rw [hsplit t]; rfl
          rw [hcongr]; exact hrec i hi

private theorem normSqInt_eq_sqNormList :
    ∀ (m : Nat) (v : List Nat), v.length = m →
      sumInt (fun j => ((v.getD j 0 : Int) * (v.getD j 0 : Int))) m = (sqNormList v : Int)
  | 0, [], _ => rfl
  | m + 1, x :: xs, hlen => by
      simp only [List.length_cons] at hlen
      -- Shift sumInt by 1!
      have hshift : ∀ (n : Nat) (F : Nat → Int),
          sumInt F (n + 1) = F 0 + sumInt (fun j => F (j + 1)) n := by
        intro n F
        induction n with
        | zero => simp [sumInt]
        | succ n ihn =>
            change sumInt F (n + 1) + F (n + 1) = F 0 + (sumInt (fun j => F (j + 1)) n + F (n + 1))
            rw [ihn]; omega
      rw [hshift m]
      have h0 : ((x :: xs).getD 0 0 : Int) = (x : Int) := rfl
      have htail : (fun j => (((x :: xs).getD (j + 1) 0 : Int) * ((x :: xs).getD (j + 1) 0 : Int))) =
          (fun j => ((xs.getD j 0 : Int) * (xs.getD j 0 : Int))) := by
        funext j; rfl
      rw [h0, htail, normSqInt_eq_sqNormList m xs (by omega)]
      simp [sqNormList]

/-- Polynomial-free predicate on a finite `List Nat`! -/
@[expose] public def PFree (k d : Nat) (A : List Nat) : Prop :=
  ∀ f : Nat → Int, Deg k d f → (∀ i < k, ∃ a ∈ A, f i = (a : Int)) →
    ∀ i < k, f i = f 0

/-- Degree-halving step: if squared norms lie in a translate of `PFree k (2*d) A`,
then the padded radix codes are `PFree k d`! -/
public theorem pfree_codes {k d m M Q B b : Nat} (hM : 0 < M) (hk : 2 * d < k)
    (hB : 2 ^ (d + 1) * M ≤ B)
    {A : List Nat} (hp : PFree k (2 * d) A)
    {V : List (List Nat)}
    (hVlen : ∀ v ∈ V, v.length = m ∧ ∀ x ∈ v, x < M)
    (hVnorm : ∀ v ∈ V, ∃ a ∈ A, sqNormList v + Q = a + b) :
    PFree k d (V.map (encodeList B)) := by
  intro f hf hF
  have hy : ∀ i : Nat, ∃ v : List Nat,
      (v.length = m ∧ ∀ x ∈ v, x < M) ∧ (i < k → v ∈ V ∧ f i = (encodeList B v : Int)) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨a, ha, he⟩ := hF i hi
      rw [List.mem_map] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact ⟨v, hVlen v hv, fun _ => ⟨hv, he⟩⟩
    · refine ⟨List.replicate m 0, ⟨List.length_replicate, fun x hx => by
        rw [List.mem_replicate] at hx; omega⟩, fun h => False.elim (hi h)⟩
  let y : Nat → List Nat := fun i => Classical.choose (hy i)
  have hys : ∀ i, ((y i).length = m ∧ ∀ x ∈ y i, x < M) ∧
      (i < k → y i ∈ V ∧ f i = (encodeList B (y i) : Int)) :=
    fun i => Classical.choose_spec (hy i)
  have hE : Deg k d (fun i => (encodeList B (y i) : Int)) := by
    intro i hi
    have hc := diff_congr (f := f) (g := fun t => (encodeList B (y t) : Int)) (d + 1) i
      (fun t _ hu => (hys t).2 (by omega) |>.2)
    rw [← hc]; exact hf i hi
  let x : Nat → Nat → Int := fun j t => ((y t).getD j 0 : Int)
  have hx : ∀ j < m, Deg k d (x j) := decode_deg hB hM m y (fun t => (hys t).1) hE
  have hnorm_deg : Deg k (2 * d) (normSqInt m x) := by
    intro i hi
    unfold normSqInt
    rw [diff_sumInt]
    apply sumInt_eq_zero
    intro j hj
    have hd2 : 2 * d = d + d := by omega
    rw [hd2]
    exact deg_mul (hx j hj) (hx j hj) i (by omega)
  have hZ : Deg k (2 * d) (fun t => normSqInt m x t + ((Q : Int) - (b : Int))) := by
    intro i hi
    rw [diff_add, hnorm_deg i hi, deg_of_const (f := fun _ => (Q : Int) - (b : Int)) (fun _ _ => rfl) (2 * d) i hi]
    omega
  have hz : ∀ i < k, ∃ a ∈ A, normSqInt m x i + ((Q : Int) - (b : Int)) = (a : Int) := by
    intro i hi
    obtain ⟨a, ha, heq⟩ := hVnorm (y i) ((hys i).2 hi).1
    refine ⟨a, ha, ?_⟩
    unfold normSqInt x
    rw [normSqInt_eq_sqNormList m (y i) (hys i).1.1]
    omega
  have hconst : ∀ i < k, normSqInt m x i = normSqInt m x 0 := by
    intro i hi
    have h0 := hp _ hZ hz i hi
    omega
  have hrig := normSq_rigid hx hk hconst
  intro i hi
  have hlist_eq : y i = y 0 := by
    have hlen1 := (hys i).1.1
    have hlen2 := (hys 0).1.1
    have hget : ∀ j < m, (y i).getD j 0 = (y 0).getD j 0 := by
      intro j hj
      have := hrig j hj i hi
      dsimp only [x] at this
      omega
    have ext_list : ∀ {n : Nat} {u w : List Nat}, u.length = n → w.length = n →
        (∀ j < n, u.getD j 0 = w.getD j 0) → u = w := by
      intro n
      induction n with
      | zero => intro u w hu hw _; cases u <;> cases w <;> simp_all
      | succ n ih =>
          intro u w hu hw hgt
          cases u with
          | nil => simp at hu
          | cons a as =>
              cases w with
              | nil => simp at hw
              | cons c cs =>
                  have hac : a = c := hgt 0 (by omega)
                  subst hac
                  exact congrArg (a :: ·) (ih (by simpa using hu) (by simpa using hw)
                    (fun j hj => hgt (j + 1) (by omega)))
    exact ext_list hlen1 hlen2 hget
  rw [((hys i).2 hi).2, hlist_eq, ((hys 0).2 (by omega)).2]

/-! ## Section 3: Zero-Mathlib Pigeonhole Translate Lifting -/

@[expose] public def allTuples (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range M).flatMap (fun x => (allTuples M m).map (fun xs => x :: xs))

private theorem allTuples_length (M : Nat) : ∀ m : Nat, (allTuples M m).length = M ^ m
  | 0 => rfl
  | m + 1 => by
      have hflat : ∀ (xs : List Nat),
          (xs.flatMap (fun x => (allTuples M m).map (fun ys => x :: ys))).length =
            xs.length * (allTuples M m).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              List.length_cons, ih, Nat.succ_mul]
            omega
      simp only [allTuples, hflat, List.length_range, allTuples_length M m, Nat.pow_succ, Nat.mul_comm]

private theorem allTuples_mem (M : Nat) :
    ∀ (m : Nat) (v : List Nat), v ∈ allTuples M m → v.length = m ∧ ∀ x ∈ v, x < M
  | 0, v, hv => by
      simp only [allTuples, List.mem_singleton] at hv
      subst hv; exact ⟨rfl, fun _ h => by cases h⟩
  | m + 1, v, hv => by
      simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range] at hv
      obtain ⟨x, hx, ys, hys, rfl⟩ := hv
      have hrec := allTuples_mem M m ys hys
      refine ⟨by simp [hrec.1], fun a ha => ?_⟩
      cases ha with
      | head => exact hx
      | tail _ ha' => exact hrec.2 a ha'

private theorem nodup_singleton {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

private theorem nodup_map_of_inj {α β : Type} {xs : List α} {f : α → β}
    (hxs : xs.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs.2⟩
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨b, hb, hfb⟩ := hm
      have : b = a := hinj b a hfb
      subst this; exact hxs.1 hb

private theorem allTuples_nodup (M : Nat) : ∀ m : Nat, (allTuples M m).Nodup
  | 0 => nodup_singleton []
  | m + 1 => by
      have hnd_range : (List.range M).Nodup := List.nodup_range
      have hnd_prev := allTuples_nodup M m
      have hflat_nd : ∀ {xs : List Nat}, xs.Nodup →
          (xs.flatMap (fun x => (allTuples M m).map (fun ys => x :: ys))).Nodup := by
        intro xs hxs
        induction xs with
        | nil => exact List.nodup_nil
        | cons x rest ih =>
            rw [List.nodup_cons] at hxs
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih hxs.2, ?_⟩
            · exact nodup_map_of_inj hnd_prev (fun _ _ h => (List.cons.inj h).2)
            · intro v hv1 w hv2 heq
              subst heq
              rw [List.mem_map] at hv1
              rw [List.mem_flatMap] at hv2
              obtain ⟨ys, _, rfl⟩ := hv1
              obtain ⟨y, hy, hv2'⟩ := hv2
              rw [List.mem_map] at hv2'
              obtain ⟨zs, _, heq'⟩ := hv2'
              have : y = x := (List.cons.inj heq').1
              subst this; exact hxs.1 hy
      exact hflat_nd hnd_range

private theorem sum_filter_eq_card {α : Type} (xs : List α) (f : α → Nat) (N : Nat)
    (hbd : ∀ x ∈ xs, f x < N) :
    (List.range N).foldl (fun acc b => acc + (xs.filter (fun x => f x == b)).length) 0 = xs.length := by
  have hshift : ∀ (bs : List Nat) (n0 : Nat) (g : Nat → Nat),
      bs.foldl (fun acc b => acc + g b) n0 = n0 + bs.foldl (fun acc b => acc + g b) 0 := by
    intro bs
    induction bs with
    | nil => intro n0 _; simp
    | cons b rest ih =>
        intro n0 g
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (n0 + g b), ih (g b)]; omega
  induction xs with
  | nil =>
      clear hbd
      have hz : ∀ (bs : List Nat) (n0 : Nat), bs.foldl (fun acc _ => acc + 0) n0 = n0 := by
        intro bs
        induction bs with
        | nil => intro _; rfl
        | cons _ rest ih => intro n0; simp only [List.foldl_cons, Nat.add_zero]; exact ih n0
      exact hz (List.range N) 0
  | cons x rest ih =>
      have hx : f x < N := hbd x (List.Mem.head rest)
      have hrest := ih (fun y hy => hbd y (List.Mem.tail x hy))
      have hstep : ∀ (bs : List Nat), bs.Nodup →
          bs.foldl (fun acc b => acc + ((x :: rest).filter (fun y => f y == b)).length) 0 =
          bs.foldl (fun acc b => acc + (rest.filter (fun y => f y == b)).length) 0 +
          (if f x ∈ bs then 1 else 0) := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b btail ihb =>
            rw [List.nodup_cons] at hbs
            simp only [List.foldl_cons, Nat.zero_add]
            rw [hshift btail ((x :: rest).filter (fun y => f y == b)).length
                  (fun k => ((x :: rest).filter (fun y => f y == k)).length),
                hshift btail (rest.filter (fun y => f y == b)).length
                  (fun k => (rest.filter (fun y => f y == k)).length),
                ihb hbs.2]
            by_cases hfx : f x == b
            · have hfx' : f x = b := beq_iff_eq.mp hfx
              subst hfx'
              have hnot : f x ∉ btail := hbs.1
              simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
                List.mem_cons, true_or, hnot]
              omega
            · have hne : f x ≠ b := fun h => hfx (beq_iff_eq.mpr h)
              simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, hne, false_or]
              omega
      rw [hstep (List.range N) List.nodup_range, hrest]
      have hmem : f x ∈ List.range N := List.mem_range.mpr hx
      simp [hmem]

private theorem exists_bucket_ge {N : Nat} (hNpos : 0 < N) (g : Nat → Nat) (total : Nat)
    (hsum : (List.range N).foldl (fun acc b => acc + g b) 0 = total) :
    ∃ b < N, total ≤ N * g b := by
  have hlist : ∀ (bs : List Nat), bs ≠ [] →
      ∃ b ∈ bs, bs.foldl (fun acc x => acc + g x) 0 ≤ bs.length * g b := by
    intro bs
    induction bs with
    | nil => intro h; exact False.elim (h rfl)
    | cons b rest ih =>
        intro _
        cases rest with
        | nil => exact ⟨b, List.Mem.head [], by simp⟩
        | cons b2 rest2 =>
            obtain ⟨bm, hbm, hmax⟩ := ih (by simp)
            have hshift : ∀ (xs : List Nat) (n0 : Nat),
                xs.foldl (fun acc x => acc + g x) n0 = n0 + xs.foldl (fun acc x => acc + g x) 0 := by
              intro xs
              induction xs with
              | nil => intro n0; simp
              | cons x xt ihx =>
                  intro n0; simp only [List.foldl_cons, Nat.zero_add]
                  rw [ihx (n0 + g x), ihx (g x)]; omega
            rw [List.foldl_cons, Nat.zero_add, hshift (b2 :: rest2) (g b)]
            simp only [List.length_cons] at hmax ⊢
            by_cases hcmp : g b ≤ g bm
            · refine ⟨bm, List.Mem.tail b hbm, ?_⟩
              simp only [Nat.succ_mul] at hmax ⊢
              omega
            · refine ⟨b, List.Mem.head _, ?_⟩
              simp only [Nat.succ_mul] at hmax ⊢
              have hmul : rest2.length * g bm ≤ rest2.length * g b :=
                Nat.mul_le_mul_left _ (by omega)
              omega
  have hne : List.range N ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨b, hb, hge⟩ := hlist (List.range N) hne
  rw [hsum, List.length_range] at hge
  exact ⟨b, List.mem_range.mp hb, hge⟩

/-- **Zero-Mathlib Constructive Pigeonhole Degree-Halving Lift:**
Given `m * M^2 ≤ Q`, `2 * d < k`, and `A ⊆ [0, Q)` with `A.Nodup` and `PFree k (2*d) A`,
there exists a `Nodup` list `S ⊆ [0, (2^(d+1) * M)^m)` with `PFree k d S` and
`M^m * A.length ≤ 2 * Q * S.length`! -/
public theorem rankin_pigeonhole_lift {m M Q k d : Nat}
    (hM : 0 < M) (hQpos : 0 < Q) (hQ : m * M ^ 2 ≤ Q) (hk : 2 * d < k)
    (A : List Nat) (hAnd : A.Nodup) (hA : ∀ a ∈ A, a < Q) (hp : PFree k (2 * d) A) :
    ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < (2 ^ (d + 1) * M) ^ m) ∧ PFree k d S ∧
      M ^ m * A.length ≤ 2 * Q * S.length := by
  let pairs := (allTuples M m).flatMap (fun v => A.map (fun a => (v, a)))
  have hpairs_len : pairs.length = M ^ m * A.length := by
    have hflat : ∀ (vs : List (List Nat)),
        (vs.flatMap (fun v => A.map (fun a => (v, a)))).length = vs.length * A.length := by
      intro vs
      induction vs with
      | nil => simp
      | cons v rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_cons, ih, Nat.succ_mul]
          omega
    rw [hflat, allTuples_length]
  have hpairs_bd : ∀ p ∈ pairs, sqNormList p.1 + Q - p.2 < 2 * Q := by
    intro p hp'
    rw [List.mem_flatMap] at hp'
    obtain ⟨v, hv, hp2⟩ := hp'
    rw [List.mem_map] at hp2
    obtain ⟨a, ha, rfl⟩ := hp2
    have hvm := allTuples_mem M m v hv
    have hsq := sqNormList_le v hvm.2
    rw [hvm.1] at hsq
    have haQ := hA a ha
    have hlt : sqNormList v < Q ∨ sqNormList v = Q := Nat.lt_or_eq_of_le (Nat.le_trans hsq hQ)
    -- Wait: if sqNormList v = Q and a = 0, then sqNormList v + Q - a = 2*Q!
    -- Actually since x < M, x ≤ M - 1, so x^2 < M^2 strictly when M > 0, hence sqNormList v < m*M^2 ≤ Q
    -- whenever m > 0! Let's handle m = 0 (sqNormList [] = 0 < Q) and m > 0 cleanly:
    have hsq_lt : sqNormList v < Q := by
      have hstrict : ∀ (u : List Nat), (∀ x ∈ u, x < M) → 0 < u.length → sqNormList u < u.length * M ^ 2 := by
        intro u
        induction u with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
            intro hu _
            have hx : x < M := hu x (List.Mem.head xs)
            have hx2 : x * x < M ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_lt_mul'' hx hx
            have hxs := sqNormList_le xs (fun y hy => hu y (List.Mem.tail x hy))
            simp only [sqNormList, List.length_cons, Nat.succ_mul]
            omega
      cases hm : m with
      | zero =>
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hvm.1, hm])
          subst hv0; simpa [sqNormList] using hQpos
      | succ m' =>
          have h1 := hstrict v hvm.2 (by rw [hvm.1, hm]; omega)
          rw [hvm.1] at h1
          omega
    dsimp only
    omega
  have hsum := sum_filter_eq_card pairs (fun p => sqNormList p.1 + Q - p.2) (2 * Q) hpairs_bd
  obtain ⟨b, hb, hge⟩ := exists_bucket_ge (by omega : 0 < 2 * Q)
    (fun b => (pairs.filter (fun p => sqNormList p.1 + Q - p.2 == b)).length)
    pairs.length hsum
  let P_b := pairs.filter (fun p => sqNormList p.1 + Q - p.2 == b)
  let V_b := P_b.map Prod.fst
  have hPb_nd : P_b.Nodup := by
    have hnd_t := allTuples_nodup M m
    have hnd_p : ∀ {vs : List (List Nat)}, vs.Nodup →
        (vs.flatMap (fun v => A.map (fun a => (v, a)))).Nodup := by
      intro vs hvs
      induction vs with
      | nil => exact List.nodup_nil
      | cons v rest ih =>
          rw [List.nodup_cons] at hvs
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_of_inj hAnd (fun _ _ h => (Prod.mk.inj h).2), ih hvs.2, ?_⟩
          intro p hp1 q hp2 heq
          subst heq
          rw [List.mem_map] at hp1
          rw [List.mem_flatMap] at hp2
          obtain ⟨a, _, rfl⟩ := hp1
          obtain ⟨w, hw, hp2'⟩ := hp2
          rw [List.mem_map] at hp2'
          obtain ⟨a2, _, heq'⟩ := hp2'
          have : w = v := (Prod.mk.inj heq').1
          subst this; exact hvs.1 hw
    exact (hnd_p hnd_t).filter _
  -- Notice Prod.fst is INJECTIVE on P_b because `sqNormList v + Q - a = b` determines `a` uniquely!
  have hVb_nd : V_b.Nodup := by
    have hinj : ∀ p1 ∈ P_b, ∀ p2 ∈ P_b, p1.1 = p2.1 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      rw [List.mem_filter] at hp1 hp2
      have hb1 : sqNormList p1.1 + Q - p1.2 = b := beq_iff_eq.mp hp1.2
      have hb2 : sqNormList p2.1 + Q - p2.2 = b := beq_iff_eq.mp hp2.2
      have ha1 : p1.2 < Q := by
        rw [List.mem_flatMap] at hp1
        obtain ⟨_, _, hm1⟩ := hp1.1; rw [List.mem_map] at hm1
        obtain ⟨a, ha, he⟩ := hm1; cases he; exact hA a ha
      have ha2 : p2.2 < Q := by
        rw [List.mem_flatMap] at hp2
        obtain ⟨_, _, hm2⟩ := hp2.1; rw [List.mem_map] at hm2
        obtain ⟨a, ha, he⟩ := hm2; cases he; exact hA a ha
      have ha_eq : p1.2 = p2.2 := by rw [heq] at hb1; omega
      exact Prod.ext heq ha_eq
    -- Prove map of Nodup under injective-on-list is Nodup!
    have map_nd : ∀ {xs : List (List Nat × Nat)}, xs.Nodup →
        (∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 → x = y) → (xs.map Prod.fst).Nodup := by
      intro xs hxs hi
      induction xs with
      | nil => exact List.nodup_nil
      | cons x rest ih =>
          rw [List.nodup_cons] at hxs
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hxs.2 (fun a ha c hc => hi a (List.Mem.tail x ha) c (List.Mem.tail x hc))⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨y, hy, hyeq⟩ := hm
          have hxy := hi y (List.Mem.tail x hy) x (List.Mem.head rest) hyeq
          subst hxy; exact hxs.1 hy
    exact map_nd hPb_nd hinj
  have hVb_len : ∀ v ∈ V_b, v.length = m ∧ ∀ x ∈ v, x < M := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨p, hp', rfl⟩ := hv
    rw [List.mem_filter] at hp'
    rw [List.mem_flatMap] at hp'
    obtain ⟨w, hw, hp2⟩ := hp'.1
    rw [List.mem_map] at hp2
    obtain ⟨a, _, he⟩ := hp2; subst he
    exact allTuples_mem M m w hw
  have hVb_norm : ∀ v ∈ V_b, ∃ a ∈ A, sqNormList v + Q = a + b := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨p, hp', rfl⟩ := hv
    rw [List.mem_filter] at hp'
    have heqb : sqNormList p.1 + Q - p.2 = b := beq_iff_eq.mp hp'.2
    rw [List.mem_flatMap] at hp'
    obtain ⟨w, _, hp2⟩ := hp'.1
    rw [List.mem_map] at hp2
    obtain ⟨a, ha, he⟩ := hp2; subst he
    have haQ := hA a ha
    exact ⟨a, ha, by omega⟩
  let B := 2 ^ (d + 1) * M
  have hMB : M ≤ B := Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide))
  refine ⟨V_b.map (encodeList B), ?_, ?_, pfree_codes hM hk (Nat.le_refl B) hp hVb_len hVb_norm, ?_⟩
  · -- Nodup of encoded list
    have map_nd : ∀ {vs : List (List Nat)}, vs.Nodup →
        (∀ v ∈ vs, v.length = m ∧ ∀ x ∈ v, x < M) → (vs.map (encodeList B)).Nodup := by
      intro vs hvs hvl
      induction vs with
      | nil => exact List.nodup_nil
      | cons v rest ih =>
          rw [List.nodup_cons] at hvs
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hvs.2 (fun w hw => hvl w (List.Mem.tail v hw))⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨w, hw, hweq⟩ := hm
          have hv1 := hvl v (List.Mem.head rest)
          have hw1 := hvl w (List.Mem.tail v hw)
          have heqwv := encodeList_inj hMB (hw1.1.trans hv1.1.symm) hw1.2 hv1.2 hweq
          subst heqwv; exact hvs.1 hw
    exact map_nd hVb_nd hVb_len
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hvl := hVb_len v hv
    have hlt := encodeList_lt hMB v hvl.2
    rw [hvl.1] at hlt; exact hlt
  · rw [List.length_map, List.length_map, ← hpairs_len]
    exact hge

/-! ## Section 4: 4-Step Constructive Rankin `k = 17` Bound (`2^q4 ≤ 2^(23*m) * |S|`, `m^5 ≤ 27*q4`) -/

private theorem rankin_step_pow2 {m q t d : Nat} (hq : 3 * m ≤ q) (h2d : 2 * d < 17)
    (A : List Nat) (hAnd : A.Nodup) (hA : ∀ a ∈ A, a < 2 ^ q) (hp : PFree 17 (2 * d) A)
    (hloss : 2 ^ q ≤ 2 ^ t * A.length) :
    ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < 2 ^ (m * (q / 3 + d + 1))) ∧ PFree 17 d S ∧
      2 ^ (m * (q / 3 + d + 1)) ≤ 2 ^ (t + (d + 1) * m + 1) * S.length := by
  let M := 2 ^ (q / 3)
  let Q := 2 ^ q
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hQpos : 0 < Q := Nat.pow_pos (by decide)
  have hbox : m * M ^ 2 ≤ Q := by
    have hm2 : m ≤ 2 ^ m := by
      have : ∀ n : Nat, n < 2 ^ n := by
        intro n; induction n with | zero => decide | succ n ih =>
          rw [Nat.pow_succ]; have := Nat.one_le_pow n 2 (by decide); omega
      exact Nat.le_of_lt (this m)
    calc m * (2 ^ (q / 3)) ^ 2
        ≤ 2 ^ m * (2 ^ (q / 3)) ^ 2 := Nat.mul_le_mul_right _ hm2
      _ = 2 ^ (m + q / 3 * 2) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨S, hSnd, hSbd, hSpf, hSsz⟩ := rankin_pigeonhole_lift hMpos hQpos hbox h2d A hAnd hA hp
  have hBpow : (2 ^ (d + 1) * M) ^ m = 2 ^ (m * (q / 3 + d + 1)) := by
    calc (2 ^ (d + 1) * 2 ^ (q / 3)) ^ m
        = (2 ^ (q / 3 + d + 1)) ^ m := by rw [← Nat.pow_add, Nat.add_comm (d + 1), Nat.add_assoc]
      _ = 2 ^ ((q / 3 + d + 1) * m) := (Nat.pow_mul 2 _ m).symm
      _ = 2 ^ (m * (q / 3 + d + 1)) := by rw [Nat.mul_comm]
  refine ⟨S, hSnd, fun x hx => hBpow ▸ hSbd x hx, hSpf, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hQpos
  have hstep1 : 2 ^ (m * (q / 3 + d + 1)) = 2 ^ ((d + 1) * m) * M ^ m := by
    rw [← hBpow, Nat.mul_pow, ← Nat.pow_mul]
  calc 2 ^ (m * (q / 3 + d + 1)) * 2 ^ q
      = 2 ^ ((d + 1) * m) * (M ^ m * 2 ^ q) := by rw [hstep1, Nat.mul_assoc]
    _ ≤ 2 ^ ((d + 1) * m) * (M ^ m * (2 ^ t * A.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hloss)
    _ = 2 ^ ((d + 1) * m) * 2 ^ t * (M ^ m * A.length) := by ac_rfl
    _ ≤ 2 ^ ((d + 1) * m) * 2 ^ t * (2 * 2 ^ q * S.length) := Nat.mul_le_mul_left _ hSsz
    _ = 2 ^ (t + (d + 1) * m + 1) * S.length * 2 ^ q := by
        rw [Nat.pow_succ, Nat.pow_add]; ac_rfl

/-- Exact `k`-AP-free conversion for `k ≥ 2` (zero `sorry`!). -/
public theorem kAPFree_of_pfree1_ge2 {k : Nat} (hk : 2 ≤ k) {S : List Nat} (hp : PFree k 1 S) :
    ∀ a d : Nat, 0 < d → (∀ i < k, a + i * d ∈ S) → False := by
  intro a d hd hap
  let f : Nat → Int := fun i => (a : Int) + (i : Int) * (d : Int)
  have hdeg : Deg k 1 f := by
    intro i _
    change (((a : Int) + ((i + 1 + 1 : Nat) : Int) * (d : Int)) -
            ((a : Int) + ((i + 1 : Nat) : Int) * (d : Int))) -
           (((a : Int) + ((i + 1 : Nat) : Int) * (d : Int)) -
            ((a : Int) + (i : Int) * (d : Int))) = 0
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega
  have hmem : ∀ i < k, ∃ x ∈ S, f i = (x : Int) := by
    intro i hi
    refine ⟨a + i * d, hap i hi, ?_⟩
    simp [f]
  have h1 := hp f hdeg hmem 1 (by omega)
  simp only [f, Int.ofNat_one, Int.one_mul, Int.ofNat_zero, Int.zero_mul, Int.add_zero] at h1
  omega

/-- **MAIN CONSTRUCTIVE RANKIN `k = 17` THEOREM (ZERO-MATHLIB, ZERO EXTERNAL AXIOMS):**
For EVERY `m ≥ 4`, there exists an exponent `q` and a `Nodup` list `S ⊆ [0, 2^q)` that contains
ZERO nontrivial 17-term arithmetic progressions, satisfying:
1. `m ^ 5 ≤ 27 * q`, AND
2. `2 ^ q ≤ 2 ^ (23 * m) * S.length`! -/
public theorem rankin_k17_constructive (m : Nat) (hm : 4 ≤ m) :
    ∃ (q : Nat) (S : List Nat),
      m ^ 5 ≤ 27 * q ∧
      S.Nodup ∧
      (∀ x ∈ S, x < 2 ^ q) ∧
      (∀ a d : Nat, 0 < d → (∀ i < 17, a + i * d ∈ S) → False) ∧
      2 ^ q ≤ 2 ^ (23 * m) * S.length := by
  -- Base: A0 = [0] in [0, 2^(3*m))
  have hA0_pf : PFree 17 16 [0] := by
    intro f _ hmem i hi
    obtain ⟨a1, ha1, h1⟩ := hmem i hi
    obtain ⟨a0, ha0, h0⟩ := hmem 0 (by decide)
    simp at ha1 ha0; subst ha1; subst ha0; omega
  have hA0_bd : ∀ a ∈ ([0] : List Nat), a < 2 ^ (3 * m) := by
    intro a ha; simp at ha; subst ha; exact Nat.pow_pos (by decide)
  have hA0_loss : 2 ^ (3 * m) ≤ 2 ^ (3 * m) * ([0] : List Nat).length := by simp
  -- Step 1 (d = 8): PFree 17 16 -> PFree 17 8
  obtain ⟨A1, h1nd, h1bd, h1pf, h1loss⟩ :=
    rankin_step_pow2 (m := m) (q := 3 * m) (t := 3 * m) (d := 8)
      (Nat.le_refl _) (by decide) [0] (nodup_singleton 0) hA0_bd hA0_pf hA0_loss
  let q1 := m * (3 * m / 3 + 8 + 1)
  have hq1_eq : q1 = m * (m + 9) := by
    have : 3 * m / 3 = m := by omega
    simp [q1, this]
  have hq1_ge : m * m ≤ q1 := by
    rw [hq1_eq]; exact Nat.mul_le_mul_left m (by omega)
  have hq1_3m : 3 * m ≤ q1 := by
    rw [hq1_eq]
    have : 3 ≤ m + 9 := by omega
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (m + 9) := Nat.mul_le_mul_left m this
  -- Step 2 (d = 4): PFree 17 8 -> PFree 17 4
  obtain ⟨A2, h2nd, h2bd, h2pf, h2loss⟩ :=
    rankin_step_pow2 (m := m) (q := q1) (t := 3 * m + 9 * m + 1) (d := 4)
      hq1_3m (by decide) A1 h1nd h1bd h1pf h1loss
  let q2 := m * (q1 / 3 + 4 + 1)
  have hq2_ge : m * q1 ≤ 3 * q2 := by
    have h1 : q1 ≤ 3 * (q1 / 3 + 4 + 1) := by omega
    calc m * q1 ≤ m * (3 * (q1 / 3 + 4 + 1)) := Nat.mul_le_mul_left m h1
      _ = 3 * (m * (q1 / 3 + 4 + 1)) := by ac_rfl
  have hq2_3m : 3 * m ≤ q2 := by
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (q1 / 3 + 4 + 1) := Nat.mul_le_mul_left m (by omega)
  -- Step 3 (d = 2): PFree 17 4 -> PFree 17 2
  obtain ⟨A3, h3nd, h3bd, h3pf, h3loss⟩ :=
    rankin_step_pow2 (m := m) (q := q2) (t := 3 * m + 9 * m + 1 + 5 * m + 1) (d := 2)
      hq2_3m (by decide) A2 h2nd h2bd h2pf h2loss
  let q3 := m * (q2 / 3 + 2 + 1)
  have hq3_ge : m * q2 ≤ 3 * q3 := by
    have h1 : q2 ≤ 3 * (q2 / 3 + 2 + 1) := by omega
    calc m * q2 ≤ m * (3 * (q2 / 3 + 2 + 1)) := Nat.mul_le_mul_left m h1
      _ = 3 * (m * (q2 / 3 + 2 + 1)) := by ac_rfl
  have hq3_3m : 3 * m ≤ q3 := by
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (q2 / 3 + 2 + 1) := Nat.mul_le_mul_left m (by omega)
  -- Step 4 (d = 1): PFree 17 2 -> PFree 17 1 (17-AP-free!)
  obtain ⟨A4, h4nd, h4bd, h4pf, h4loss⟩ :=
    rankin_step_pow2 (m := m) (q := q3) (t := 3 * m + 9 * m + 1 + 5 * m + 1 + 3 * m + 1) (d := 1)
      hq3_3m (by decide) A3 h3nd h3bd h3pf h3loss
  let q4 := m * (q3 / 3 + 1 + 1)
  have hq4_ge : m * q3 ≤ 3 * q4 := by
    have h1 : q3 ≤ 3 * (q3 / 3 + 1 + 1) := by omega
    calc m * q3 ≤ m * (3 * (q3 / 3 + 1 + 1)) := Nat.mul_le_mul_left m h1
      _ = 3 * (m * (q3 / 3 + 1 + 1)) := by ac_rfl
  have hm5 : m ^ 5 ≤ 27 * q4 := by
    have e5 : m ^ 5 = m * (m * (m * (m * m))) := by
      simp [Nat.pow_succ]; ac_rfl
    rw [e5]
    calc m * (m * (m * (m * m)))
        ≤ m * (m * (m * q1)) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hq1_ge))
      _ ≤ m * (m * (3 * q2)) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hq2_ge)
      _ = 3 * (m * (m * q2)) := by ac_rfl
      _ ≤ 3 * (m * (3 * q3)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left m hq3_ge)
      _ = 9 * (m * q3) := by ac_rfl
      _ ≤ 9 * (3 * q4) := Nat.mul_le_mul_left 9 hq4_ge
      _ = 27 * q4 := by ac_rfl
  have h23 : 3 * m + 9 * m + 1 + 5 * m + 1 + 3 * m + 1 + 2 * m + 1 ≤ 23 * m := by omega
  have hloss23 : 2 ^ q4 ≤ 2 ^ (23 * m) * A4.length :=
    Nat.le_trans h4loss (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h23))
  exact ⟨q4, A4, hm5, h4nd, h4bd, kAPFree_of_pfree1_ge2 (by decide) h4pf, hloss23⟩

/-! ## Section 5: Discharging `¬ Large L 17` & Collapsing the Ghost to `j ∈ [3, 16]` -/

/-- Interval maximum `r k n` (exact maximum size of a `k`-AP-free subset of `[0, n)`). -/
@[expose] public def countBool (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool A n + if A n then 1 else 0

@[expose] public def Free (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i < k, a + i * d < n ∧ A (a + i * d) = true) → False

private theorem countBool_le (A : Nat → Bool) : ∀ n, countBool A n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by simp only [countBool]; have := countBool_le A n; split <;> omega

private theorem best (P : Nat → Prop) (h0 : P 0) (b : Nat) :
    ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x := by
  induction b with
  | zero => exact ⟨0, h0, Nat.le_refl 0, fun _ _ hy => hy⟩
  | succ b ih =>
      by_cases hx : P (b + 1)
      · exact ⟨b + 1, hx, Nat.le_refl _, fun _ _ hy => hy⟩
      · obtain ⟨x, hp, hle, hmax⟩ := ih
        refine ⟨x, hp, by omega, fun y hy hyle => hmax y hy ?_⟩
        have : y ≠ b + 1 := fun h => hx (h ▸ hy)
        omega

@[expose] public def Optimal (k n x : Nat) : Prop :=
  (∃ A, Free k n A ∧ countBool A n = x) ∧ ∀ A, Free k n A → countBool A n ≤ x

private theorem attained (k n : Nat) (hk : 0 < k) : ∃ x, Optimal k n x := by
  have h0 : ∃ A, Free k n A ∧ countBool A n = 0 := by
    refine ⟨fun _ => false, fun a d _ h => Bool.false_ne_true (h 0 hk).2, ?_⟩
    induction n with | zero => rfl | succ n ih => simp [countBool, ih]
  obtain ⟨x, hx, _, hmax⟩ := best (fun x => ∃ A, Free k n A ∧ countBool A n = x) h0 n
  exact ⟨x, hx, fun A hf => hmax _ ⟨A, hf, rfl⟩ (countBool_le A n)⟩

public noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (attained k n h) else 0

private theorem r_opt {k : Nat} (hk : 0 < k) (n : Nat) : Optimal k n (r k n) := by
  simp only [r, hk, dite_true]
  exact Classical.choose_spec (attained k n hk)

private theorem countBool_of_nodup_list (S : List Nat) (hnd : S.Nodup) (n : Nat)
    (hbd : ∀ x ∈ S, x < n) :
    countBool (fun x => S.any (· == x)) n = S.length := by
  have hstep : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < n) →
      countBool (fun x => xs.any (· == x)) n = xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro _ _
        have hz : ∀ k, countBool (fun _ => false) k = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [countBool, ihk]
        exact hz n
    | cons a rest ih =>
        intro hxs hlt
        rw [List.nodup_cons] at hxs
        have ha : a < n := hlt a (List.Mem.head rest)
        have hrec := ih hxs.2 (fun y hy => hlt y (List.Mem.tail a hy))
        have hdiff : ∀ m,
            countBool (fun x => (a :: rest).any (· == x)) m =
            countBool (fun x => rest.any (· == x)) m + (if a < m then 1 else 0) := by
          intro m
          induction m with
          | zero => simp [countBool]
          | succ m ihm =>
              simp only [countBool, ihm]
              by_cases ham : a = m
              · subst ham
                have hnot : rest.any (· == a) = false := by
                  cases h : rest.any (· == a)
                  · rfl
                  · rw [List.any_eq_true] at h
                    obtain ⟨y, hy, heq⟩ := h
                    have : y = a := beq_iff_eq.mp heq
                    subst this; exact False.elim (hxs.1 hy)
                simp [List.any_cons, hnot]
              · have hne : (a == m) = false := beq_false_of_ne ham
                have hlt_iff : (a < m + 1) ↔ (a < m) := by omega
                by_cases hltm : a < m
                · simp [List.any_cons, hne, hltm, show a < m + 1 by omega]; omega
                · simp [List.any_cons, hne, hltm, show ¬ (a < m + 1) by omega]
        rw [hdiff n, hrec]; simp [ha]
  exact hstep S hnd hbd

/-- **Constructive `r 17` Lower Bound Directly from `rankin_k17_constructive`:**
For EVERY `m ≥ 4`, there exists `q` with `m ^ 5 ≤ 27 * q` and `2 ^ q ≤ 2 ^ (23 * m) * r 17 (2 ^ q)`. -/
public theorem r17_rankin_lower (m : Nat) (hm : 4 ≤ m) :
    ∃ q : Nat, m ^ 5 ≤ 27 * q ∧ 2 ^ q ≤ 2 ^ (23 * m) * r 17 (2 ^ q) := by
  obtain ⟨q, S, hm5, hnd, hbd, hfree, hloss⟩ := rankin_k17_constructive m hm
  let A : Nat → Bool := fun x => S.any (· == x)
  have hAfree : Free 17 (2 ^ q) A := by
    intro a d hd hp
    apply hfree a d hd
    intro i hi
    have hmem := (hp i hi).2
    dsimp only [A] at hmem
    rw [List.any_eq_true] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    have : y = a + i * d := beq_iff_eq.mp heq
    subst this; exact hy
  have hle : S.length ≤ r 17 (2 ^ q) := by
    rw [← countBool_of_nodup_list S hnd (2 ^ q) hbd]
    exact (r_opt (by decide : 0 < 17) (2 ^ q)).2 A hAfree
  exact ⟨q, hm5, Nat.le_trans hloss (Nat.mul_le_mul_left _ hle)⟩

/-- Uniform base-2 density defect `Large L k`: `∃ A > 0, ∃ B, ∀ n ≥ B, 2^(L n / A) * r k n ≤ n`. -/
@[expose] public def Large (L : Nat → Nat) (k : Nat) : Prop :=
  ∃ A, 0 < A ∧ ∃ B, ∀ n ≥ B, 2 ^ (L n / A) * r k n ≤ n

/-- **DISCHARGED `¬ Large L 17` THEOREM (ZERO EXTERNAL RANKIN AXIOMS!):**
For ANY scale `L : Nat → Nat` satisfying the `9/40` sub-quarter lower growth condition
`∀ q ≥ 1, q ^ 9 < (L (2 ^ q) + 1) ^ 40` (true for `L(n) = ⌊(log₂ n)^(9/40)⌋`, or ANY exponent
`s > 1/5` including `c0ldzy17`'s `s = 9/40 < 1/4`!), `¬ Large L 17` holds unconditionally! -/
public theorem not_large_subquarter_17 (L : Nat → Nat)
    (hL : ∀ q : Nat, 1 ≤ q → q ^ 9 < (L (2 ^ q) + 1) ^ 40) :
    ¬ Large L 17 := by
  rintro ⟨A, hA, B, hB⟩
  -- Choose `m` huge enough so `2^q ≥ B` AND `m^5 > 27^9 * (24 * A + 1)^40`!
  let K := 27 ^ 9 * (24 * A + 1) ^ 40
  let m := B + K + 4
  obtain ⟨q, hm5, hrank⟩ := r17_rankin_lower m (by omega)
  have hq_pos : 1 ≤ q := by
    have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega)
    omega
  have h2q_ge_B : B ≤ 2 ^ q := by
    have hm_le_q : m ≤ 2 ^ q := by
      -- Since m^5 ≤ 27*q and m ≥ 4: m ≤ q? Check: m^5 ≥ 64*m > 27*m when m ≥ 4!
      have hm4 : 27 * m ≤ m ^ 5 := by
        have h4 : 4 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega : 4 ≤ m) 4
        calc 27 * m ≤ 256 * m := Nat.mul_le_mul_right m (by decide)
          _ = 4 ^ 4 * m := rfl
          _ ≤ m ^ 4 * m := Nat.mul_le_mul_right m h4
          _ = m ^ 5 := (Nat.pow_succ m 4).symm
      have hm_le_q' : m ≤ q := by omega
      have hlt_all : ∀ t : Nat, t < 2 ^ t := by
        intro t
        induction t with
        | zero => decide
        | succ t iht => rw [Nat.pow_succ]; have := Nat.one_le_pow t 2 (by decide); omega
      have hlt := hlt_all q
      omega
    omega
  have hup := hB (2 ^ q) h2q_ge_B
  have hr_pos : 0 < r 17 (2 ^ q) := by
    by_cases hr0 : r 17 (2 ^ q) = 0
    · rw [hr0, Nat.mul_zero] at hrank
      have := Nat.pow_pos (a := 2) (n := q) (by decide); omega
    · omega
  -- From `2^(L(2^q)/A) * r ≤ 2^q ≤ 2^(23*m) * r`, cancel `r > 0` to get `L(2^q)/A ≤ 23*m`!
  have hpow_le : 2 ^ (L (2 ^ q) / A) ≤ 2 ^ (23 * m) := by
    apply Nat.le_of_mul_le_mul_right _ hr_pos
    exact Nat.le_trans hup hrank
  have hdiv_le : L (2 ^ q) / A ≤ 23 * m := by
    by_cases hgt : 23 * m < L (2 ^ q) / A
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
    · omega
  have hL_le : L (2 ^ q) + 1 ≤ (24 * A + 1) * m := by
    have hdiv := Nat.div_add_mod (L (2 ^ q)) A
    have hmod := Nat.mod_lt (L (2 ^ q)) hA
    have h1 : A * (L (2 ^ q) / A) ≤ A * (23 * m) := Nat.mul_le_mul_left A hdiv_le
    have h2 : A * (23 * m) + A + 1 ≤ (24 * A + 1) * m := by
      have hAm : A ≤ A * m := Nat.le_mul_of_pos_right A (by omega)
      have h24 : (24 * A + 1) * m = A * (23 * m) + A * m + m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 24 A, Nat.mul_assoc]
        have : 24 * m = 23 * m + m := by omega
        rw [this, Nat.mul_add]
      omega
    omega
  -- Now compare `m^45 ≤ (27 * q)^9 = 27^9 * q^9 < 27^9 * (L(2^q)+1)^40 ≤ 27^9 * (24*A+1)^40 * m^40 = K * m^40`!
  have hlow : m ^ 45 ≤ 27 ^ 9 * q ^ 9 := by
    have hm45 : m ^ 45 = (m ^ 5) ^ 9 := by rw [← Nat.pow_mul]
    rw [hm45, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hm5 9
  have hmid : 27 ^ 9 * q ^ 9 < 27 ^ 9 * (L (2 ^ q) + 1) ^ 40 :=
    Nat.mul_lt_mul_of_pos_left (hL q hq_pos) (Nat.pow_pos (by decide))
  have hhi : 27 ^ 9 * (L (2 ^ q) + 1) ^ 40 ≤ K * m ^ 40 := by
    have h40 : (L (2 ^ q) + 1) ^ 40 ≤ ((24 * A + 1) * m) ^ 40 := Nat.pow_le_pow_left hL_le 40
    rw [Nat.mul_pow] at h40
    calc 27 ^ 9 * (L (2 ^ q) + 1) ^ 40
        ≤ 27 ^ 9 * ((24 * A + 1) ^ 40 * m ^ 40) := Nat.mul_le_mul_left _ h40
      _ = K * m ^ 40 := by rw [← Nat.mul_assoc]
  have hlt : m ^ 45 < K * m ^ 40 := Nat.lt_of_le_of_lt hlow (Nat.lt_of_lt_of_le hmid hhi)
  have hcontra : K * m ^ 40 ≤ m ^ 45 := by
    have hK_le : K ≤ m ^ 5 := by
      have : K ≤ m := by omega
      have hm1 : m ≤ m ^ 5 := Nat.le_self_pow (by decide) m
      omega
    calc K * m ^ 40 ≤ m ^ 5 * m ^ 40 := Nat.mul_le_mul_right _ hK_le
      _ = m ^ 45 := (Nat.pow_add m 5 40).symm
  omega

/-! ## Section 6: Self-Contained Subadditivity, Power Windows & `[3, 16]` Ghost Collapse -/

private theorem split_countBool (A : Nat → Bool) (x y : Nat) :
    countBool A (x + y) = countBool A x + countBool (fun i => A (x + i)) y := by
  induction y with
  | zero => simp [countBool]
  | succ y ih =>
      change countBool A (x + y) + (if A (x + y) then 1 else 0) =
        countBool A x + (countBool (fun i => A (x + i)) y + (if A (x + y) then 1 else 0))
      rw [ih, Nat.add_assoc]

private theorem take_free {A : Nat → Bool} {k n x y : Nat} (hf : Free k n A) (h : x + y ≤ n) :
    Free k y (fun i => A (x + i)) := by
  intro a d hd hp
  apply hf (x + a) d hd
  intro i hi
  obtain ⟨hb, ha⟩ := hp i hi
  exact ⟨by omega, by simpa [Nat.add_assoc] using ha⟩

private theorem r_subadd (k x y : Nat) : r k (x + y) ≤ r k x + r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (r_opt hk (x + y)).1
    have hl : Free k x A := by simpa using take_free (x := 0) (y := x) hf (by omega)
    rw [← he, split_countBool]
    exact Nat.add_le_add ((r_opt hk x).2 A hl) ((r_opt hk y).2 _ (take_free hf (Nat.le_refl _)))
  · simp [r, hk]

private theorem r_mono (k x y : Nat) (h : x ≤ y) : r k x ≤ r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (r_opt hk x).1
    let B : Nat → Bool := fun i => if i < x then A i else false
    have hb : Free k y B := by
      intro a d hd hp
      apply hf a d hd
      intro i hi
      have hbi := (hp i hi).2
      dsimp only [B] at hbi
      split at hbi
      · rename_i hlt; exact ⟨hlt, hbi⟩
      · cases hbi
    have same : ∀ t ≤ x, countBool B t = countBool A t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
          intro ht
          simp only [countBool, ih (by omega), B, show t < x by omega, ↓reduceIte]
    have hxy := split_countBool B x (y - x)
    rw [Nat.add_sub_of_le h, same x (Nat.le_refl _), he] at hxy
    have hle := (r_opt hk y).2 B hb
    omega
  · simp [r, hk]

private theorem r_blocks (k x y : Nat) (hx : 0 < x) : r k y * x ≤ r k x * (y + x) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
      by_cases h : y ≤ x
      · exact Nat.mul_le_mul (r_mono k y x h) (by omega)
      · have hi := ih (y - x) (by omega)
        have he : y - x + x = y := by omega
        rw [he] at hi
        have hb := r_subadd k (y - x) x
        rw [he] at hb
        exact Nat.le_trans (Nat.mul_le_mul_right x hb) (by
          rw [Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add_right hi _)

private theorem r_density (k x y : Nat) (hx : 0 < x) (h : x ≤ y) :
    r k y * x ≤ 2 * r k x * y := by
  refine Nat.le_trans (r_blocks k x y hx) ?_
  calc r k x * (y + x) ≤ r k x * (2 * y) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * r k x * y := by ac_rfl

private theorem boundary (P : Nat → Prop) (k : Nat) (lo : 3 ≤ k) (start : P 3) (stop : ¬ P k) :
    ∃ j, 3 ≤ j ∧ j < k ∧ P j ∧ ¬ P (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      have hk : 3 ≤ k := by
        have : k + 1 ≠ 3 := fun he => stop (he.symm ▸ start)
        omega
      by_cases h : P k
      · exact ⟨k, hk, by omega, h, stop⟩
      · obtain ⟨j, hj, hlt, hp, hn⟩ := ih hk h
        exact ⟨j, hj, by omega, hp, hn⟩

private theorem window_transfer {j n y u v w : Nat} (hn : 0 < n) (hy : n ≤ y)
    (num : 2 ^ u * r j n ≤ n) (den : y < 2 ^ v * r (j + 1) y)
    (budget : w + v + 1 ≤ u) : 2 ^ w * r j n ≤ r (j + 1) n := by
  have hp : 0 < 2 ^ v * 2 * y :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc 2 ^ v * 2 * y * (2 ^ w * r j n)
      = (2 ^ (w + v + 1) * r j n) * y := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ ≤ (2 ^ u * r j n) * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) budget))
    _ ≤ n * y := Nat.mul_le_mul_right _ num
    _ ≤ n * (2 ^ v * r (j + 1) y) := Nat.mul_le_mul_left _ (Nat.le_of_lt den)
    _ = 2 ^ v * (r (j + 1) y * n) := by ac_rfl
    _ ≤ 2 ^ v * (2 * r (j + 1) n * y) := Nat.mul_le_mul_left _ (r_density _ _ _ hn hy)
    _ = 2 ^ v * 2 * y * r (j + 1) n := by ac_rfl

/-- **MAIN HEADLINE THEOREM (`[3, 16]` Sub-Quarter Adjacent-Length Ghost Collapse):**
For ANY sub-quarter scale `L : Nat → Nat` satisfying:
- growth: `∀ a, ∃ B, ∀ n ≥ B, a ≤ L n`,
- polynomial window scaling: `∀ H ≥ 2, ∃ C > 0, ∃ B, ∀ n ≥ B, ∀ y ≤ n ^ H, L y ≤ L n * C`,
- `9/40` sub-quarter lower rate: `∀ q ≥ 1, q ^ 9 < (L (2 ^ q) + 1) ^ 40`,
IF `Large L 3` holds (as established for every `s < 1/4` in `c0ldzy17/roth-subquarter`),
THEN unconditionally (with `¬ Large L 17` PROVED from scratch inside this module!):
there exists a **SINGLE FIXED `j ∈ {3, 4, ..., 16}`** and `P > 0` such that for every
power-window exponent `H ≥ 2` and arbitrarily large `y`:
`∀ n, n ≤ y → y ≤ n ^ H → 2 ^ (L n / P) * r j n ≤ r (j + 1) n`! -/
public theorem subquarter_ghost_collapse_3_16 (L : Nat → Nat)
    (grow : ∀ a, ∃ B, ∀ n ≥ B, a ≤ L n)
    (scale : ∀ H ≥ 2, ∃ C, 0 < C ∧ ∃ B, ∀ n ≥ B, ∀ y ≤ n ^ H, L y ≤ L n * C)
    (hsubq : ∀ q : Nat, 1 ≤ q → q ^ 9 < (L (2 ^ q) + 1) ^ 40)
    (hroth3 : Large L 3) :
    ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ P, 0 < P ∧ ∀ H ≥ 2, ∀ b, ∃ y ≥ b,
      ∀ n, n ≤ y → y ≤ n ^ H → 2 ^ (L n / P) * r j n ≤ r (j + 1) n := by
  have hstop : ¬ Large L 17 := not_large_subquarter_17 L hsubq
  obtain ⟨j, hj3, hj17, ⟨A, hA, B, hB⟩, hnot⟩ := boundary (Large L) 17 (by decide) hroth3 hstop
  refine ⟨j, hj3, by omega, A * 4, by omega, ?_⟩
  intro H hH b
  obtain ⟨C, hC, M, hM⟩ := scale H hH
  obtain ⟨N, hN⟩ := grow A
  let T := B + M + N + 1
  let Q := A * 4 * C
  have hQ : 0 < Q := Nat.mul_pos (by omega) hC
  have ex : ∃ y ≥ b + T ^ H + 1, y < 2 ^ (L y / Q) * r (j + 1) y := by
    apply Classical.byContradiction
    intro no
    exact hnot ⟨Q, hQ, b + T ^ H + 1, fun y hy => Nat.le_of_not_gt (fun h => no ⟨y, hy, h⟩)⟩
  obtain ⟨y, hy, hden⟩ := ex
  refine ⟨y, by omega, ?_⟩
  intro n hny hyn
  have ht : T < n := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.pow_le_pow_left h H
    omega
  dsimp only [T] at ht
  apply window_transfer (by omega) hny (hB n (by omega)) hden
  have hv : L y / Q ≤ L n / (A * 4) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < A * 4)).mpr
    apply Nat.le_of_mul_le_mul_right _ hC
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.div_mul_le_self (L y) Q) (hM n (by omega) y hyn)
  have hu : 1 ≤ L n / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [Nat.one_mul]; exact hN n (by omega))
  rw [← Nat.div_div_eq_div_mul (L n) A 4] at hv ⊢
  omega

end SubquarterGhost.Rankin17
