import BtcLean.Impl.ISA.HandlerStage

/-!
  # Inside an opcode function on btcd's main stack

  An opcode function opens a frame below the frame of the dispatcher and calls
  methods of the stack. This module follows the known words of that frame and
  the total change since the entry. The addresses count from the base of the
  frame. The caller's stack pointer at the entry is `size` bytes higher, and
  its argument slots start 8 bytes after that.

  Checked claims:
  * The prologue, stores to the frame and calls keep these facts.
  * At the return the change fits the contract of the opcode function.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Segwit (Fields puts look covers puts_changes gap_disjoint)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts between two steps of an opcode function. Its frame has `size`
bytes at `f`, and callees may use `d` bytes below. It may write `args` bytes of
its argument slots and the ranges `rs` of the main stack. The frame holds the
words of the list `l`. Since the entry with the memory `first`, at most `cost`
was taken from the heap. -/
structure Body (G : Ground) (f : Word) (d size args : Nat) (rs : List (Word × Nat))
    (first : Memory) (cost : Nat) (l : List (Nat × Word)) (m : Memory) : Prop where
  /-- The stack area, the inputs and the main stack. -/
  stage : Stage G ⟨f, d, size + 48⟩ m
  /-- The known words of the frame. -/
  words : FrameWords m f l
  /-- The change since the entry. -/
  spent : GoSpent G.H (f + word size) ((f + word (size + 8), args) :: rs) cost first m
  /-- The other changes belong to the main stack. -/
  only : ∀ r ∈ rs, r ∈ home G

/-- The words of the list lie in the frame or in the argument slots above it,
and outside the `n` bytes at offset `o`. -/
def Avoids (l : List (Nat × Word)) (o n top : Nat) : Bool :=
  l.all fun r => (Nat.ble (r.1 + 8) o || Nat.ble (o + n) r.1) && Nat.ble (r.1 + 8) top

variable {p : Permissions} {H : GoHeap} {f g : Word} {G : Ground} {I : Word → Prop}
  {start first m heap : Memory} {d D size args cost more o n k : Nat} {l q : List (Nat × Word)}
  {st : Fields} {rs qs : List (Word × Nat)} {its : List Item}

/-- A change as seen from the entry. The stack below the entry is unused again
after the return. -/
theorem rise (fr : GoFrame p H ⟨f, d, size + 48⟩ g I start m) (deep : k ≤ d)
    (s : GoSpent H (f - word k) rs cost m heap)
    (cover : ∀ r ∈ rs, (∃ o n, r = (f + word o, n) ∧ o + n ≤ size) ∨ r ∈ qs) :
    GoSpent H (f + word size) qs cost m heap := by
  have low := fr.held.deep
  have high := (fr.held.base fr.held.write).1
  dsimp only at low high
  have base : (f + word size).toNat = f.toNat + size := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine ⟨s.grown, fun x safe off => s.kept x (safe.deeper ?_) fun r mem => ?_⟩
  · rw [StackArea.below_nat (by omega), base]
    omega
  rcases cover r mem with ⟨o, n, rfl, fits⟩ | other
  · have place := x.isLt
    have split := safe.high
    rw [base] at split
    dsimp only
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact off r other

namespace Body

/-- The base of the frame as a part of the stack area. -/
theorem low (b : Body G f d size args rs first cost l m) :
    Span G.p.readable f (size + 48) ∧ Span G.p.writable f (size + 48) ∧ f.toNat % 8 = 0 :=
  ⟨b.stage.frame.held.base b.stage.frame.held.read,
    b.stage.frame.held.base b.stage.frame.held.write, b.stage.frame.aligned⟩

/-- Stores to the frame and to the argument slots stay in the stack area. -/
theorem puts_inside (b : Body G f d size args rs first cost l m) (few : args ≤ 40)
    (cover : covers [(0, size), (size + 8, args)] st = true) :
    GoSpent G.H f [(f + word 0, size), (f + word (size + 8), args)] 0 m (Segwit.puts m f st) ∧
      GoSpent G.H f [(f + word 0, size + 48)] 0 m (Segwit.puts m f st) := by
  have fr := b.stage.frame
  have writes : Changes [(f + word 0, size), (f + word (size + 8), args)] m (Segwit.puts m f st) :=
    puts_changes cover
  have inner : ∀ x r, r ∈ [(f + word 0, size), (f + word (size + 8), args)] →
      size + 48 ≤ (x - (f + word 0)).toNat → r.2 ≤ (x - r.1).toNat := by
    intro x r one far
    have high := (fr.held.base fr.held.write).1
    dsimp only at high
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · dsimp only
      omega
    have bound := f.isLt
    have place := x.isLt
    dsimp only
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at far ⊢
    omega
  have s : GoSpent G.H f [(f + word 0, size), (f + word (size + 8), args)] 0 m
      (Segwit.puts m f st) :=
    .plain (fun x mine => writes x fun r one => inner x r one
      (fr.held.off_high (off := 0) (fr.held.records x mine) (by dsimp only; omega)))
      fun x _ off => writes x off
  exact ⟨s, s.grown, fun x _ off => writes x fun r one => inner x r one (off _ (.head _))⟩

/-- Stores to the frame and to the argument slots change only the known
words. -/
theorem puts (b : Body G f d size args rs first cost l m) (few : args ≤ 40)
    (cover : covers [(0, size), (size + 8, args)] st = true)
    (next : q.map (fun r => look r.1 st (l.lookup r.1)) = q.map (fun r => some r.2)) :
    Body G f d size args rs first cost q (Segwit.puts m f st) := by
  have fr := b.stage.frame
  obtain ⟨s, wide⟩ := b.puts_inside few cover
  have up := rise (qs := (f + word (size + 8), args) :: rs) fr (k := 0) (Nat.zero_le _)
    (by simpa [word] using s) fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact .inl ⟨0, size, by simp [word], by omega⟩
      exact .inr (.head _)
  exact ⟨b.stage.next (wide.wider (qs := spots G.vm G.main G.rows (f + word 0) (size + 48))
    (by simp [spots]) le_rfl) (by dsimp only; omega), b.words.puts next, b.spent.trans up, b.only⟩

/-- A store to a free slot adds one known word. -/
theorem keep {o : Nat} {w : Word} (b : Body G f d size args rs first cost l m) (few : args ≤ 40)
    (inside : o + 8 ≤ size) (small : size ≤ 4096)
    (free : ∀ r ∈ l, r.1 + 8 ≤ size ∧ (r.1 + 8 ≤ o ∨ o + 8 ≤ r.1)) :
    Body G f d size args rs first cost ((o, w) :: l) (Segwit.puts m f [(o, 8, w)]) := by
  have cover : covers [(0, size), (size + 8, args)] [(o, 8, w)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true, Bool.or_eq_true,
      Bool.and_eq_true, Nat.ble_eq]
    omega
  refine { b.puts (q := []) few cover rfl with words := fun r mem => ?_ }
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Scan.read_eight _ _ _
  obtain ⟨low, apart⟩ := free r mem
  exact ((gap_disjoint (b := o) (k := 8) (c := r.1) (n := 8) (by omega) (by omega)
    (by omega)).read_store _ _).trans (b.words r mem)

/-- The same stores leave the main stack alone. -/
theorem puts_items (b : Body G f d size args rs first cost l m) (few : args ≤ 40)
    (cover : covers [(0, size), (size + 8, args)] st = true) (items : Items G its m) :
    Items G its (Segwit.puts m f st) :=
  b.stage.same items (b.puts_inside few cover).2 (by dsimp only; omega)

/-- A frame without known words, just before its prologue. -/
theorem fresh (e : Stage G ⟨f + word size, D, 48⟩ first) (deep : size + d ≤ D)
    (even : size % 8 = 0) (only : ∀ r ∈ rs, r ∈ home G) :
    Body G f d size args rs first 0 [] first := by
  have c := e.callee (k := size) (d := d) (top := size + 48) deep (by dsimp only; omega) even
  rw [show StackArea.callee ⟨f + word size, D, 48⟩ size d (size + 48) = ⟨f, d, size + 48⟩ from
    congrArg (fun b => (⟨b, d, size + 48⟩ : StackArea)) (BitVec.add_sub_cancel _ _)] at c
  exact ⟨c, List.forall_mem_nil _, .refl, only⟩

/-- The prologue opens the frame. -/
theorem enter (e : Stage G ⟨f + word size, D, 48⟩ first) (few : args ≤ 40)
    (deep : size + d ≤ D) (even : size % 8 = 0) (only : ∀ r ∈ rs, r ∈ home G)
    (cover : covers [(0, size), (size + 8, args)] st = true)
    (next : q.map (fun r => look r.1 st none) = q.map (fun r => some r.2)) :
    Body G f d size args rs first 0 q (Segwit.puts first f st) :=
  puts (l := []) (fresh e deep even only) few cover next

/-- The prologue leaves the main stack alone. -/
theorem enter_items (e : Stage G ⟨f + word size, D, 48⟩ first) (few : args ≤ 40)
    (deep : size ≤ D) (even : size % 8 = 0)
    (cover : covers [(0, size), (size + 8, args)] st = true) (items : Items G its first) :
    Items G its (Segwit.puts first f st) :=
  puts_items (d := 0) (rs := []) (fresh e (by omega) even (List.forall_mem_nil _)) few cover
    items

/-- A call of a routine on the main stack. Its argument slots are the `n` bytes
at offset `o` of the frame. -/
theorem call (b : Body G f d size args rs first cost l m) (deep : k ≤ d)
    (s : GoSpent G.H (f - word k) ((f + word o, n) :: rs) more m heap)
    (avoid : Avoids l o n (size + 48) = true) (fits : o + n ≤ size) (small : size ≤ 4096) :
    Body G f d size args rs first (cost + more) l heap := by
  have fr := b.stage.frame
  have up := rise (qs := (f + word (size + 8), args) :: rs) fr deep s fun r one => by
    rcases List.mem_cons.mp one with rfl | other
    · exact .inl ⟨o, n, rfl, fits⟩
    exact .inr (.tail _ other)
  have own : GoSpent G.H f ((f + word o, n) :: rs) more m heap := by
    refine ⟨s.grown, fun x safe off => s.kept x ?_ off⟩
    exact fr.held.safe safe deep
  simp only [Avoids, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at avoid
  have wide : GoSpent G.H f (spots G.vm G.main G.rows (f + word o) n) more m heap :=
    own.wider (fun r one => (List.mem_cons.mp one).elim (fun h => h ▸ .head _) fun h =>
      .tail _ (b.only r h)) le_rfl
  refine ⟨b.stage.next wide (by dsimp only; omega), b.words.spent own (fun r mem =>
    fr.slot (avoid r mem).2) fun r mem s one => ?_, b.spent.trans up, b.only⟩
  obtain ⟨gap, inner⟩ := avoid r mem
  rcases List.mem_cons.mp one with rfl | one
  · exact gap_disjoint (by omega) (by omega) (by omega)
  have mine := b.only s one
  simp only [home, List.mem_cons, List.not_mem_nil, or_false] at mine
  rcases mine with rfl | rfl
  · exact (b.stage.depth.frame fr (off := r.1) (l := 8) inner).flip
  exact (b.stage.rows.frame fr (off := r.1) (l := 8) inner).flip

/-- A call at the stack pointer of the frame, or a stretch without a call. -/
theorem step (b : Body G f d size args rs first cost l m)
    (s : GoSpent G.H f ((f + word o, n) :: rs) more m heap)
    (avoid : Avoids l o n (size + 48) = true) (fits : o + n ≤ size) (small : size ≤ 4096) :
    Body G f d size args rs first (cost + more) l heap :=
  b.call (k := 0) (Nat.zero_le _) (by rwa [show f - word 0 = f from BitVec.sub_zero _]) avoid
    fits small

/-- A bound on the cost can grow. -/
theorem raise (b : Body G f d size args rs first cost l m) (le : cost ≤ more) :
    Body G f d size args rs first more l m :=
  { b with spent := b.spent.wider (fun _ h => h) le }

end Body

end BtcLean.Impl.ISA.Handler
