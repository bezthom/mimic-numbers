import Std

/- Base 4 mimic numbers, divisor 2. Project initiated by Thomas Bezabeh.
   The AI-generated formalization uses only Lean's standard library. -/
namespace Mimic

def f (n : Nat) : Nat :=
  if n = 0 then 0 else 2 * f (n / 4) + n % 4
termination_by n
decreasing_by omega

theorem digits (n : Nat) : f n = 2 * f (n / 4) + n % 4 := by
  by_cases hn : n = 0
  · subst n
    have e : f 0 = 0 := by rw [f]; rfl
    simp [e]
  · rw [f, if_neg hn]

theorem low (n : Nat) (h : n < 4) : f n = n := by
  have e : f 0 = 0 := by rw [f]; rfl
  rw [digits, show n / 4 = 0 by omega, e]; omega

theorem parity (n : Nat) : f n % 2 = n % 2 := by rw [digits]; omega

-- List every inverse image by choosing its last digit.
def fiber : Nat → List Nat
  | 0 => [0]
  | 1 => [1]
  | t+2 => (fiber (t/2+1)).map (fun q => 4*q + t%2) ++
           (fiber (t/2)).map (fun q => 4*q + t%2 + 2)
termination_by t => t
decreasing_by all_goals omega

theorem count (t : Nat) : (fiber t).length = t/2+1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => rw [fiber]; rfl
    | t+2 =>
      rw [fiber, List.length_append, List.length_map, List.length_map,
          ih (t/2+1) (by omega), ih (t/2) (by omega)]
      omega

theorem positive (n : Nat) (h : 0 < n) : 0 < f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : n < 4
    · rwa [low n h4]
    have := ih (n/4) (by omega) (by omega)
    rw [digits]; omega

theorem exactFiber (t n : Nat) : n ∈ fiber t ↔ f n = t := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    match t with
    | 0 | 1 =>
      rw [fiber, List.mem_singleton]
      by_cases h : n < 4
      · rw [low n h]
      have := positive (n/4) (by omega)
      rw [digits]; omega
    | t+2 =>
      rw [fiber, List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
        · rw [digits, show (4*q+t%2)/4 = q by omega,
              (ih (t/2+1) (by omega) q).mp hq]; omega
        · rw [digits, show (4*q+t%2+2)/4 = q by omega,
              (ih (t/2) (by omega) q).mp hq]; omega
      · rw [digits]
        intro e
        by_cases h : n%4 < 2
        · exact .inl ⟨n/4, (ih (t/2+1) (by omega) _).mpr (by omega), by omega⟩
        · exact .inr ⟨n/4, (ih (t/2) (by omega) _).mpr (by omega), by omega⟩

theorem uniqueFiber (t : Nat) : (fiber t).Nodup := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => rw [fiber]; simp
    | t+2 =>
      rw [fiber, List.Nodup, List.pairwise_append, List.pairwise_map, List.pairwise_map]
      refine ⟨List.Pairwise.imp ?_ (ih (t/2+1) (by omega)),
        List.Pairwise.imp ?_ (ih (t/2) (by omega)), ?_⟩
      · intro a b h; dsimp; omega
      · intro a b h; dsimp; omega
      · intro a ha b hb
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
        omega

theorem squareBound (n : Nat) : n ≤ f n * f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · omega
    have H := ih (n/4) (by omega)
    have h := Nat.mul_le_mul_left 4 H
    have d : n%4 ≤ n%4 * (n%4) := by
      by_cases e : n%4 = 0
      · omega
      simpa using Nat.mul_le_mul_left (n%4) (show 1 ≤ n%4 by omega)
    rw [digits, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_mul_mul_comm 2 _ 2 _]
    omega

theorem atPower (k : Nat) : f (2^k * 2^k) = 2^k := by
  induction k with
  | zero => exact low 1 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_mul_mul_comm 2 _ 2 _, digits,
        show 2*2*(2^k * 2^k)/4 = 2^k*2^k by omega, ih]; omega

-- At most the lower half of the inputs strictly below a power of four
-- can map to its square root or less.
theorem gap (k n : Nat) (hn : n < 2^k * 2^k) (hf : f n ≤ 2^k) :
    2*n ≤ 2^k * 2^k ∧ (2*n = 2^k * 2^k → f n = 2^k) := by
  induction k generalizing n with
  | zero => simp at hn ⊢; omega
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_mul_mul_comm 2 _ 2 _] at hn ⊢
    rw [Nat.pow_succ', digits] at hf
    obtain ⟨le,eq⟩ := ih (n/4) (by omega) (by omega)
    rw [digits]
    by_cases e : 2*(n/4) = 2^k*2^k
    · have := eq e; omega
    · cases k with
      | zero => simp at hn hf ⊢; omega
      | succ k =>
        rw [Nat.pow_succ', Nat.mul_mul_mul_comm 2 _ 2 _] at le e ⊢
        omega

theorem digitBound (k n : Nat) (hn : n < 2^k * 2^k) :
    f n + 3 ≤ 3 * 2^k := by
  induction k generalizing n with
  | zero =>
    simp at hn
    rw [low n (by omega)]; simp [hn]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_mul_mul_comm 2 _ 2 _] at hn
    have := ih (n/4) (by omega)
    rw [digits, Nat.pow_succ']; omega


-- First hitting times and inverse trees.
def iter : Nat → Nat → Nat
  | 0, n => n
  | j+1, n => iter j (f n)

def First (h n : Nat) := iter h n = 2 ∧ ∀ i, i < h → iter i n ≠ 2

def back : Nat → Nat → List Nat
  | 0, t => [t]
  | j+1, t => (fiber t).flatMap (back j)

theorem mem (j t n : Nat) : n ∈ back j t ↔ iter j n = t := by
  induction j generalizing t n with
  | zero => simp [back, iter]
  | succ j ih =>
    simp only [back, List.mem_flatMap, exactFiber, ih]
    have shift : ∀ i x, iter i (f x) = f (iter i x) := by
      intro i
      induction i with
      | zero => intro x; rfl
      | succ i e => intro x; exact e (f x)
    simp [iter, shift j n, eq_comm]

theorem unique (j t : Nat) : (back j t).Nodup := by
  induction j generalizing t with
  | zero => simp [back]
  | succ j ih =>
    rw [back, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun a _ => ih a, List.Pairwise.imp ?_ (uniqueFiber t)⟩
    intro a b h x hx y hy e
    subst y
    exact h (((mem j a x).mp hx).symm.trans ((mem j b x).mp hy))

theorem iterAdd (j k n : Nat) : iter (j+k) n = iter k (iter j n) := by
  induction j generalizing n with
  | zero => simp [iter]
  | succ j ih => rw [Nat.succ_add, iter, iter, ih]

theorem firstBack (m j n t : Nat) (ht : First m t) (hne : t ≠ 2)
    (hn : n ∈ back j t) : First (j+m) n := by
  have fixedTwo (i : Nat) : iter i 2 = 2 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iter, low 2 (by decide), ih]
  have eq := (mem j t n).mp hn
  refine ⟨by rw [iterAdd, eq, ht.1], ?_⟩
  intro i hi he
  by_cases h : i ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterAdd, he, fixedTwo] at eq
    exact hne eq.symm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
    rw [iterAdd, eq] at he
    exact ht.2 k (by omega) he

def peak (h : Nat) := 2^(2^h)

theorem peakStep (h : Nat) : peak (h+1) = peak h * peak h := by
  unfold peak
  rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]

theorem firstPeak (h : Nat) : First h (peak h) := by
  induction h with
  | zero => exact ⟨rfl, by intros; omega⟩
  | succ h ih =>
    have e : f (peak (h+1)) = peak h := by rw [peakStep]; exact atPower _
    refine ⟨by rw [iter,e,ih.1], ?_⟩
    intro i hi
    cases i with
    | zero =>
      have : 2 ≤ peak h := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ 2^h from Nat.pow_pos (by decide))
      have := Nat.mul_le_mul this this
      rw [iter, peakStep]; omega
    | succ i => rw [iter,e]; exact ih.2 i (by omega)

theorem bound (j n t : Nat) (hn : iter j n ≤ t) : n ≤ t^(2^j) := by
  induction j generalizing n with
  | zero => simpa [iter] using hn
  | succ j ih =>
    have e := ih (f n) hn
    rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    exact Nat.le_trans (squareBound n) (Nat.mul_le_mul e e)

def level : Nat → List Nat
  | 0 => [2]
  | h+1 => back h 4

theorem levelExact (h n : Nat) : n ∈ level h ↔ First h n := by
  cases h with
  | zero => simp [level, First, iter]
  | succ h =>
    rw [level]
    constructor
    · exact firstBack 1 h n 4 (firstPeak 1) (by decide)
    · intro H
      have e := H.1
      rw [iterAdd h 1] at e
      change f (iter h n) = 2 at e
      have hz := (exactFiber 2 _).mpr e
      have fx : fiber 2 = [4,2] := by rw [fiber]; simp [fiber]
      rw [fx] at hz
      have ne := H.2 h (by omega)
      simp at hz
      exact (mem h 4 n).mpr (hz.resolve_right ne)

theorem levelUnique (h : Nat) : (level h).Nodup := by
  cases h with
  | zero => simp [level]
  | succ h => exact unique h 4

theorem domain (n : Nat) : (∃ h, First h n) ↔ 0 < n ∧ n % 2 = 0 := by
  constructor
  · rintro ⟨h,H⟩
    have e := H.1
    clear H
    induction h generalizing n with
    | zero => rw [iter] at e; omega
    | succ h ih =>
      have p := ih (f n) e
      rw [parity] at p
      by_cases hn : n < 4
      · rw [low n hn] at p; exact p
      · omega
  · rintro ⟨p,ev⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 4
      · have : n = 2 := by omega
        subst n
        exact ⟨0, firstPeak 0⟩
      have dec : ∀ t, f t ≤ t := by
        intro t
        induction t using Nat.strongRecOn with
        | ind t step =>
          by_cases z : t = 0
          · rw [low t (by omega)]; exact Nat.le_refl _
          have := step (t/4) (by omega)
          rw [digits]; omega
      have lt : f n < n := by
        have := dec (n/4)
        rw [digits]; omega
      obtain ⟨k,H⟩ := ih (f n) lt (positive n p) (by rwa [parity])
      refine ⟨k+1,H.1,?_⟩
      intro i hi
      cases i with
      | zero => rw [iter]; omega
      | succ i => exact H.2 i (by omega)

theorem maximum (h : Nat) : peak h ∈ level h ∧ ∀ n ∈ level h, n ≤ peak h := by
  refine ⟨(levelExact _ _).mpr (firstPeak h), ?_⟩
  intro n hn
  exact bound h n 2 (Nat.le_of_eq ((levelExact h n).mp hn).1)

def N (h : Nat) := (level h).length


-- Count inverse paths using the branching bounds at every depth.
theorem flatBounds (l : List Nat) (g : Nat → List Nat) (a b : Nat)
    (h : ∀ t ∈ l, a ≤ (g t).length ∧ (g t).length ≤ b) :
    l.length * a ≤ (l.flatMap g).length ∧ (l.flatMap g).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have := ih (fun x hx => h x (by simp [hx]))
    have := h t (by simp)
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, List.flatMap_cons, List.length_append]
    omega

theorem upperTree (j t : Nat) (ht : 2 ≤ t) :
    (back j t).length ≤ t^(2^j-1) := by
  induction j generalizing t with
  | zero => simp [back]
  | succ j ih =>
    rw [back]
    have aux : ∀ q ∈ fiber t, 0 ≤ (back j q).length ∧
        (back j q).length ≤ (t*t)^(2^j-1) := by
      intro q hq
      have e := (exactFiber t q).mp hq
      have q2 : 2 ≤ q := by
        by_cases h : q < 2
        · rw [low q (by omega)] at e; omega
        · omega
      have b := squareBound q
      rw [e] at b
      exact ⟨Nat.zero_le _,Nat.le_trans (ih q q2) (Nat.pow_le_pow_left b _)⟩
    apply Nat.le_trans (flatBounds _ _ _ _ aux).2
    rw [count, ← Nat.pow_two, ← Nat.pow_mul]
    have p : 0 < 2^j := Nat.pow_pos (by decide)
    rw [show 2^(j+1)-1 = 2*(2^j-1)+1 by rw [Nat.pow_succ]; omega, Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)

theorem lowerTree (j a t : Nat) (ht : 2^(a+4) ≤ t) :
    2^((2^j-1)*a) ≤ (back j t).length := by
  induction j generalizing a t with
  | zero => simp [back]
  | succ j ih =>
    rw [back]
    have aux : ∀ q ∈ fiber t, 2^((2^j-1)*(a+a)) ≤ (back j q).length ∧
        (back j q).length ≤ (t*t)^(2^j-1) := by
      intro q hq
      have e := (exactFiber t q).mp hq
      have lo : 2^(a+a+4) ≤ q := by
        rw [show a+a+4 = a+2+(a+2) by omega, Nat.pow_add]
        by_cases H : q < 2^(a+2)*2^(a+2)
        · have hb := digitBound (a+2) q H
          rw [e, Nat.pow_add 2 a 2] at hb
          rw [Nat.pow_add 2 a 4] at ht
          omega
        · omega
      have b := squareBound q
      rw [e] at b
      have q2 : 2 ≤ q := Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a+a+4 by omega)) lo
      exact ⟨ih (a+a) q lo,Nat.le_trans (upperTree j q q2) (Nat.pow_le_pow_left b _)⟩
    apply Nat.le_trans _ (flatBounds _ _ _ _ aux).1
    rw [count]
    have p : 0 < 2^j := Nat.pow_pos (by decide)
    have ee : (2^(j+1)-1)*a = a + (2^j-1)*(a+a) := by
      rw [show 2^(j+1)-1 = 1+((2^j-1)+(2^j-1)) by rw [Nat.pow_succ]; omega,
        Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    rw [ee, Nat.pow_add]
    rw [Nat.pow_add 2 a 4] at ht
    exact Nat.mul_le_mul_right _ (by omega)

theorem listBound (l s : List Nat) (hl : l.Nodup) (hs : ∀ n ∈ l, n ∈ s) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hl
    have ha := hs a (by simp)
    have h := ih (s.erase a) nd (by
      intro n hn
      have ne : n ≠ a := by intro e; subst n; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs n (by simp [hn])))
    have pos : 0 < s.length := by cases s <;> simp_all
    rw [List.length_erase_of_mem ha] at h
    rw [List.length_cons]; omega

theorem lower (j m : Nat) (hm : 4 ≤ 2^m) :
    2^((2^j-1)*(2^m-4)) ≤ N (j+m) := by
  have hp : 2^(2^m-4+4) ≤ peak m := by rw [Nat.sub_add_cancel hm]; exact Nat.le_refl _
  have big : 2^4 ≤ peak m := Nat.pow_le_pow_right (by decide) hm
  apply Nat.le_trans (lowerTree j _ _ hp)
  apply listBound _ _ (unique j (peak m))
  intro n hn
  exact (levelExact _ _).mpr (firstBack m j n _ (firstPeak m) (by omega) hn)

theorem upper (j m : Nat) :
    N (j+m) ≤ (peak m / 2)^(2^j) + 1 + (peak m)^(2^j-1) := by
  have hp : 2 ≤ peak m := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ 2^m from Nat.pow_pos (by decide))
  let L := (peak m / 2)^(2^j)
  have incl : ∀ n ∈ level (j+m), n ∈ List.range (L+1) ++ back j (peak m) := by
    intro n hn
    have e := ((levelExact _ _).mp hn).1
    rw [iterAdd] at e
    have p := bound m (iter j n) 2 (Nat.le_of_eq e)
    change iter j n ≤ peak m at p
    rw [List.mem_append, List.mem_range, mem]
    by_cases eq : iter j n = peak m
    · exact .inr eq
    left
    cases m with
    | zero =>
      rw [iter] at e
      exact False.elim (eq e)
    | succ m =>
      have lt : iter j n < peak (m+1) := by omega
      rw [peakStep] at lt
      rw [iter] at e
      have le := bound m (f (iter j n)) 2 (Nat.le_of_eq e)
      have half := (gap (2^m) (iter j n) lt le).1
      change 2*iter j n ≤ peak m * peak m at half
      rw [← peakStep] at half
      exact Nat.lt_succ_of_le (bound j n (peak (m+1)/2) (by omega))
  have c := listBound _ _ (levelUnique _) incl
  rw [List.length_append, List.length_range] at c
  exact Nat.le_trans c (Nat.add_le_add_left (upperTree j _ hp) _)


-- A uniform two-sided estimate. The ratio peak h / N h is between
-- peak (h/2) / 3 and the ninth power of peak (h/2).
theorem distribution (h : Nat) (hh : 4 ≤ h) :
    N h * peak (h/2) ≤ 3 * peak h ∧ peak h ≤ N h * peak (h/2)^9 := by
  let m := h/2
  let j := h-m
  have split : h = j+m := by unfold j m; omega
  have mj : m ≤ j := by unfold j m; omega
  have jm : j ≤ m+1 := by unfold j m; omega
  have hm : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ m by unfold m; omega)
  have pj : 1 ≤ 2^j := Nat.pow_pos (by decide)
  have mt : 2^m ≤ 2^j := Nat.pow_le_pow_right (by decide) mj
  have jt := Nat.pow_le_pow_right (by decide : 0 < 2) jm
  rw [Nat.pow_succ] at jt
  change N h * peak m ≤ 3 * peak h ∧ peak h ≤ N h * peak m^9
  rw [split]
  have peakEq : peak (j+m) = (peak m)^(2^j) := by
    unfold peak
    rw [Nat.add_comm j m, Nat.pow_add 2 m, Nat.pow_mul]
  constructor
  · have H := Nat.mul_le_mul_right (peak m) (upper j m)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at H
    have fst : (peak m / 2)^(2^j) * peak m ≤ peak (j+m) := by
      have q : peak m ≤ 2^(2^j) := Nat.pow_le_pow_right (by decide) mt
      apply Nat.le_trans (Nat.mul_le_mul_left _ q)
      rw [← Nat.mul_pow, peakEq]
      exact Nat.pow_le_pow_left (by omega) _
    have snd : peak m ≤ peak (j+m) :=
      Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ j+m by omega))
    have trd : peak m^(2^j-1) * peak m = peak (j+m) := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pj, peakEq]
    omega
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ (lower j m hm))
    unfold peak
    rw [Nat.pow_add 2 j m, ← Nat.pow_mul, ← Nat.pow_add 2 ((2^j-1)*(2^m-4))]
    apply Nat.pow_le_pow_right (by decide)
    have e : 2^j * 2^m = (2^j-1)*(2^m-4) + (2^j-1)*4 + 2^m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pj]
    omega

#print axioms count
#print axioms exactFiber
#print axioms uniqueFiber
#print axioms domain
#print axioms levelExact
#print axioms levelUnique
#print axioms maximum
#print axioms lower
#print axioms upper
#print axioms distribution
end Mimic
