import Std
/- Project initiated by Thomas Bezabeh. ChatGPT developed and formalized this argument. -/
namespace Split
def f (n : Nat) : Nat :=
  if n = 0 then 0 else 2 * f (n / 4) + n % 4
termination_by n
decreasing_by omega

theorem digits (n d : Nat) (hd : d < 4) : f (4*n+d) = 2*f n+d := by
  by_cases h : 4*n+d = 0
  · have : n = 0 := by omega
    subst n
    have : d = 0 := by omega
    subst d
    simp [f]
  rw [f, if_neg h, show (4*n+d)/4=n by omega, show (4*n+d)%4=d by omega]

theorem high (k a x : Nat) (hx : x < 4^k) :
    f (4^k*a+x) = 2^k*f a + f x := by
  induction k generalizing x with
  | zero =>
    simp at hx
    subst x
    have z : f 0 = 0 := by rw [f]; rfl
    simp [z]
  | succ k ih =>
    rw [Nat.pow_succ'] at hx; rw [Nat.pow_succ',Nat.mul_assoc]
    have H := ih (x/4) (by omega)
    rw [show 4*(4^k*a)+x = 4*(4^k*a+x/4)+x%4 by omega, digits _ _ (by omega), H,
        Nat.pow_succ',Nat.mul_assoc]
    have D := digits (x/4) (x%4) (by omega)
    rw [show 4*(x/4)+x%4=x by omega] at D
    omega

def S : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | n+1,g => S n g + g n

theorem congrS (n : Nat) (g h : Nat → Nat) (e : ∀ i, i<n → g i = h i) : S n g = S n h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S,S,ih (by intros;apply e; omega),e n (by omega)]

theorem joinS (n m : Nat) (g : Nat → Nat) : S (n+m) g = S n g + S m (fun i => g (n+i)) := by
  induction m with
  | zero => simp [S]
  | succ m ih => rw [← Nat.add_assoc,S,ih,S,Nat.add_assoc]

def four (g : Nat → Nat) (i : Nat) := g (2*i)+g (2*i+1)+g (2*i+2)+g (2*i+3)

theorem fold (n : Nat) (g : Nat → Nat) :
    S (4*n) (fun x => g (f x)) = S n (fun x => four g (f x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,S,S,S,S,ih,S]
    simp only [four,digits _ 3 (by decide),digits _ 2 (by decide),digits _ 1 (by decide)]
    have z := digits n 0 (by decide)
    simp only [Nat.add_zero] at z
    rw [z]; omega

theorem cyclic (n : Nat) (g : Nat → Nat) (h : ∀ i, i<2 → g (2*n+i) = g i) :
    S n (four g) = 2*S (2*n) g := by
  have E (m : Nat) : S m (four g) + g 0 + g 1 =
      2*S (2*m) g + g (2*m) + g (2*m+1) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [S,Nat.mul_succ,S,S,four]
      rw [show 2*m+2+1 = 2*m+3 by omega]
      omega
  have := E n
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  simp only [Nat.add_zero] at h0
  omega

theorem uniform (k : Nat) (g : Nat → Nat)
    (period : ∀ i, i+3 ≤ 2^(k+1) → g (2*2^(k+1)+i) = g i) :
    S (4^(k+1)) (fun x => g (f x)) = 2^k*S (2*2^(k+1)) g := by
  induction k generalizing g with
  | zero =>
    change S 4 (fun x => g (f x)) = 1*S 4 g
    rw [Nat.one_mul]; apply congrS; intro i hi
    have e : f i = i := by rw [f]; split <;> first | omega | rw [show i/4=0 by omega, show f 0 = 0 by rw [f];rfl]; omega
    rw [e]
  | succ k ih =>
    rw [show 2^(k+1+1) = 2*2^(k+1) by rw [Nat.pow_succ']] at period ⊢
    rw [show 4^(k+1+1) = 4*4^(k+1) by rw [Nat.pow_succ'],fold,ih (four g)]
    · rw [cyclic _ _ (by intro i hi; apply period; have := Nat.pow_pos (by decide : 0 < 2) (n:=k); rw [show 2^(k+1) = 2*2^k by rw [Nat.pow_succ']]; omega)]
      rw [← Nat.mul_assoc,Nat.mul_comm (2^k) 2,show 2^(k+1) = 2*2^k by rw [Nat.pow_succ']]
    · intro i hi
      unfold four
      have e (j : Nat) (hj : j<4) :
          g (2*(2*2^(k+1)+i)+j) = g (2*i+j) := by
        rw [show 2*(2*2^(k+1)+i)+j = 2*(2*2^(k+1))+(2*i+j) by omega,period _ (by omega)]
      have e0 := e 0 (by decide)
      simp only [Nat.add_zero] at e0
      rw [e0,e 1 (by decide),e 2 (by decide),e 3 (by decide)]

def hit : Nat → Nat → Nat
 | 0,n => if n = 2 then 1 else 0
 | h+1,n => if n = 2 then 0 else hit h (f n)

theorem oddZero (h n : Nat) (hn : n%2=1) : hit h n = 0 := by
  induction h generalizing n with
  | zero => simp [hit,show n ≠ 2 by omega]
  | succ h ih =>
    rw [hit,if_neg (by omega)]
    apply ih
    rw [f,if_neg (by omega)]
    omega

def B (k : Nat) := 2^(2^k)
def C (k a h : Nat) := S (B k) (fun i => hit h (B k*a+i))

theorem square (k : Nat) : B (k+1) = B k * B k := by
  unfold B
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]

theorem radix (k : Nat) : B (k+1) = 4^(2^k) := by
  unfold B
  rw [Nat.pow_succ',Nat.pow_mul]

theorem large (k : Nat) : 4 ≤ B (k+1) := by
  rw [radix]
  have e : 0 < 2^k := Nat.pow_pos (by decide)
  exact Nat.pow_le_pow_right (by decide : 0<4) e

theorem same (k a h i : Nat) (ha : 2 ≤ a) (hb : a ≤ 3) (hi : i < B (k+1)) :
    hit (h+1) (B (k+1)*(a+2)+i) = hit (h+1) (B (k+1)*a+i) := by
  have E : f (a+2) = f a := by
    rcases (show a = 2 ∨ a = 3 by omega) with rfl|rfl <;> simp [f]
  have L := large k
  have p := Nat.mul_le_mul_left (B (k+1)) ha
  rw [Nat.mul_add,hit,if_neg (by omega),hit,if_neg (by omega),← Nat.mul_add,
    radix] 
  rw [radix] at hi
  rw [high _ _ _ hi,high _ a _ hi,E]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem transfer (k a h : Nat) (ha : 2 ≤ a) (hb : a ≤ 5) :
    2*C (k+2) a (h+2) = B (k+1)*(C (k+1) 2 (h+1)+C (k+1) 3 (h+1)) := by
  let P := B (k+1)
  have L : 4 ≤ P := large k
  have R : f a = 2 ∨ f a = 3 := by
    rcases (show a=2 ∨ a=3 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl|rfl <;> simp [f]
  have D : ∀ i, i<P → hit (h+1) (P*(f a+2)+i) = hit (h+1) (P*f a+i) :=
    fun i hi => same k _ h i (by omega) (by omega) hi
  let g := fun t => hit (h+1) (P*f a+t)
  have per : ∀ i, i<P → g (2*P+i)=g i := by
    intro i hi
    unfold g
    rw [← Nat.add_assoc,Nat.mul_comm 2,← Nat.mul_add,D i hi]
  have eq : C (k+2) a (h+2) = S (4^(2^(k+1))) (fun x => g (f x)) := by
    unfold C
    rw [radix]
    apply congrS
    intro i hi
    have H := Nat.mul_le_mul_left (4^(2^(k+1))) ha
    have J := large (k+1)
    rw [radix] at J
    rw [hit,if_neg (by omega),high _ a _ hi]
    rfl
  have U : 2*S (4^(2^(k+1))) (fun x => g (f x)) = P*S (2*P) g := by
    have T (r : Nat) (hr : 0 < r) (e : P = 2^r) :
        2*S (4^r) (fun x => g (f x)) = P*S (2*P) g := by
      cases r with
      | zero => omega
      | succ r =>
        rw [uniform r g (by intro i hi; rw [← e]; apply per; omega),← Nat.mul_assoc,e,
          show 2^(r+1) = 2*2^r by rw [Nat.pow_succ']]
    exact T _ (Nat.pow_pos (by decide)) rfl
  rw [eq,U]
  apply congrArg (P * ·)
  rw [Nat.two_mul,joinS]
  unfold g
  simp only [← Nat.add_assoc,← Nat.mul_succ]
  rcases R with r|r <;> rw [r]
  · rfl
  · rw [Nat.add_comm]
    unfold C
    apply congrArg (· + S P (fun i => hit (h+1) (P*3+i)))
    apply congrS
    intro i hi
    exact same k 2 h i (by decide) (by decide) hi


theorem seed :
    C 1 2 2 + C 1 3 2 = 1 ∧ C 1 2 3 + C 1 3 3 = 3 := by
  have z : f 0 = 0 := by rw [f]; rfl
  have e1 : f 1 = 1 := by rw [f]; simp [z]
  have e2 : f 2 = 2 := by rw [f]; simp [z]
  have e3 : f 3 = 3 := by rw [f]; simp [z]
  have e4 : f 4 = 2 := by rw [f]; simp [e1]
  have e5 : f 5 = 3 := by rw [f]; simp [e1]
  have e6 : f 6 = 4 := by rw [f]; simp [e1]
  have e7 : f 7 = 5 := by rw [f]; simp [e1]
  have e8 : f 8 = 4 := by rw [f]; simp [e2]
  have e9 : f 9 = 5 := by rw [f]; simp [e2]
  have e10 : f 10 = 6 := by rw [f]; simp [e2]
  have e11 : f 11 = 7 := by rw [f]; simp [e2]
  have e12 : f 12 = 6 := by rw [f]; simp [e3]
  have e13 : f 13 = 7 := by rw [f]; simp [e3]
  have e14 : f 14 = 8 := by rw [f]; simp [e3]
  have e15 : f 15 = 9 := by rw [f]; simp [e3]
  simp [C,show B 1 = 4 by decide,S,hit,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]

theorem law (k a : Nat) (ha : 2 ≤ a) (hb : a ≤ 5) :
    8*C (k+2) a (k+3) = B (k+2) ∧ 8*C (k+2) a (k+4) = 3*B (k+2) := by
  induction k generalizing a with
  | zero =>
    have u := transfer 0 a 1 ha hb
    have v := transfer 0 a 2 ha hb
    rw [seed.1,show B (0+1)=4 by decide] at u
    rw [seed.2,show B (0+1)=4 by decide] at v
    rw [show B (0+2)=16 by decide]
    change 2*C 2 a 3 = 4 at u
    change 2*C 2 a 4 = 12 at v
    change 8*C 2 a 3 = 16 ∧ 8*C 2 a 4 = 48
    omega
  | succ k ih =>
    obtain ⟨u,v⟩ := ih 2 (by decide) (by decide)
    obtain ⟨s,t⟩ := ih 3 (by decide) (by decide)
    have E (h d : Nat) (p : 8*C (k+2) 2 (h+1) = d*B (k+2))
        (q : 8*C (k+2) 3 (h+1) = d*B (k+2)) :
        8*C (k+3) a (h+2) = d*B (k+3) := by
      have m := transfer (k+1) a h ha hb
      have e : 4*(C (k+2) 2 (h+1)+C (k+2) 3 (h+1))=d*B (k+2) := by omega
      rw [show 8=4*2 by decide,Nat.mul_assoc,m, Nat.mul_left_comm 4,e,
          square (k+2),Nat.mul_left_comm (B (k+2))]
    constructor
    · simpa only [Nat.one_mul] using E (k+2) 1 (by simpa) (by simpa)
    · exact E (k+3) 3 v t
#print axioms law
#print axioms oddZero
#print axioms transfer
#print axioms uniform
end Split


