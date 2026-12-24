import BtcLean.Impl.ISA.ScriptBlock
import BtcLean.Impl.ISA.X86.CheckSigGrowEnter
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.Slots

/-!
  # Finding room for one more script byte on x86-64

  prevector::insert adds a byte at a given position. The signature check
  only ever inserts at the end. The function first decides whether the
  object has room and asks for half as much again if it has not.

  Checked claims:
  * With room left the code reaches the common insertion at +59.
  * A full object leads to one growth call with the new capacity.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of prevector::insert. -/
abbrev insert : Word := coreAMD64PrevectorInsertBase

/-- The capacity requested for `n` bytes. -/
def slack (n : Nat) : Nat := n / 2 + n

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs obj data back guard src : Word} {n c : Nat}

/-- The words that the epilogue reads. -/
def insertSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8, guard), (16, g 3), (24, g 5), (32, g 12), (40, g 13), (48, g 14), (56, back)]

/-- The registers at the insertion of a byte from `src`. -/
structure InsertLive (r g : Nat → Word) (obj src : Word) (n : Nat) : Prop where
  /-- RBX: the position. -/
  index : r 3 = word n
  /-- RBP: the object. -/
  obj : r 5 = obj
  /-- R14: the address of the new byte. -/
  src : r 14 = src
  /-- R15 is not used. -/
  rest : r 15 = g 15

/-- The state at +59. -/
structure InsertReady (p : Permissions) (m : Memory) (g : Nat → Word)
    (sp fs guard back obj data src : Word) (n : Nat) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = insert + 59
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The saved arguments. -/
  live : InsertLive t.regs g obj src n
  /-- R13: the address of the new byte's place. -/
  place : t.regs 13 = data + word n
  /-- RDX: the length. -/
  length : t.regs 2 = word n
  /-- The written slots. -/
  keep : Changes (spots sp [(8, 48)]) m t.mem
  /-- The saved words. -/
  saved : Slots t.mem sp (insertSaved g guard back)

/-- The call that grows the object. -/
structure InsertGrow (p : Permissions) (m : Memory) (g : Nat → Word)
    (sp fs guard back obj src : Word) (n : Nat) (t : State) (heap : Memory) : Prop where
  /-- The call. -/
  call : Calling sp fs t.regs heap grow (insert + 171) t
  /-- The saved arguments. -/
  live : InsertLive t.regs g obj src n
  /-- R13: the position again. -/
  place : t.regs 13 = word n
  /-- RDI: the object. -/
  dst : t.regs 7 = obj
  /-- RSI: the requested capacity. -/
  want : t.regs 6 = word (slack (n + 1))
  /-- The written slots. -/
  keep : Changes (spots sp [(8, 48)]) m heap
  /-- The saved words. -/
  saved : Slots heap sp (insertSaved g guard back)

/-- A short inline script has room. -/
theorem insertInline (code : Linked p m) (room : StackRoom p 4160 64 0 sp)
    (top : r 4 = sp + 56#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 56#64) 8 = back)
    (dst : r 7 = obj) (at_ : r 6 = obj + word n) (byte : r 2 = src)
    (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨insert + 0, r, f, m, fs⟩
      (InsertReady p m g sp fs guard back obj obj src n) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  have some : (word n == 28#64) = false := by
    have := Counts.same (n := n) (k := 28) (by omega) (by decide)
    rw [show word 28 = 28#64 from rfl] at this
    rw [this]; simp; omega
  rw [some] at direct
  rw [calleeSaved_all] at kept
  x86_steps 9 code ex room [top, dst, at_, byte, field, low, value, direct, some,
    Counts.signed (n := n) (by omega), Counts.low28, Counts.distance, StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign gap, StackReads.foreignTop gap,
    (by omega : n ≤ 28), decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] 59
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, ?_⟩,
    BitVec.add_comm _ _, rfl, ?_, ?_⟩
  · simp [put_apply, kept]
  · spot_changes
  · simp only [Slots, insertSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]

/-- An external script has room below its capacity. -/
theorem insertBlock (code : Linked p m) (room : StackRoom p 4160 64 0 sp)
    (top : r 4 = sp + 56#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 56#64) 8 = back)
    (dst : r 7 = obj) (at_ : r 6 = data + word n) (byte : r 2 = src)
    (access : UserSpan p.readable obj 32)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 obj 32)
    (block : ScriptBlock m obj data c n) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨insert + 0, r, f, m, fs⟩ (fun t =>
      n < c ∧ InsertReady p m g sp fs guard back obj data src n t ∨
      n = c ∧ ∃ heap, InsertGrow p m g sp fs guard back obj src n t heap) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, ptr, cap, fits, cs⟩ := block
  have low := Counts.low (n := n + 29) (by omega)
  have low1 := Counts.low (n := c) (by omega)
  have low2 := Counts.low (n := n + 1) (by omega)
  have low3 := Counts.low (n := n) (by omega)
  have low4 := Counts.low (n := slack (n + 1)) (by unfold slack; omega)
  have half := Counts.half (n := n + 1) (by omega)
  have low5 := Counts.low (n := (n + 1) / 2) (by omega)
  have sum : word ((n + 1) / 2) + word (n + 1) = word (slack (n + 1)) := Counts.add _ _
  have value := Counts.value (n := n + 29) (by omega)
  have value1 := Counts.value (n := c) (by omega)
  have value2 := Counts.value (n := n + 1) (by omega)
  have less : word (n + 29) + 18446744073709551588#64 = word (n + 1) := by
    rw [show n + 29 = n + 1 + 28 from rfl, ← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have less2 : word (n + 29) + 18446744073709551587#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have big : decide (n + 29 ≤ 28) = false := by simp
  have direct := Counts.inline (n := n + 29) (by omega)
  have a0 : UserSpan p.readable obj 8 := access.head 8 (by decide)
  have a8 : UserSpan p.readable (obj + 8#64) 4 := access.at_ 8 4 (by decide)
  have a28 : UserSpan p.readable (obj + 28#64) 4 := access.at_ 28 4 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 obj 8 := fun i lt => gap i (by omega)
  have g8 := gap.field 8 4 (by decide)
  have g28 := gap.field 28 4 (by decide)
  rw [calleeSaved_all] at kept
  x86_steps 8 code ex room [top, dst, at_, byte, field, ptr, cap, low, low1, low2, low3, value,
    value1, value2, direct, big, less, Counts.signed (n := n) (by omega), Counts.low28,
    Counts.distance, StackReads.foreign away, StackReads.foreignTop away, StackReads.foreign g0,
    StackReads.foreignTop g0, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g28, StackReads.foreignTop g28, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases full : c < n + 1
  · simp only [full, decide_true, ↓reduceIte]
    x86_walk code ex room [dst, half, sum, low2, low4, low5]
    refine ⟨by dsimp only; decide, _, .refl, .inr ⟨by omega, _, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, ?_, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply, kept]
    · spot_changes
    · simp only [Slots, insertSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]
  · simp only [full, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [less2, low3] 59
    refine ⟨by dsimp only; decide, _, .refl, .inl ⟨by omega, rfl, rfl, rfl, ⟨rfl, rfl, rfl, ?_⟩,
      BitVec.add_comm _ _, rfl, ?_, ?_⟩⟩
    · simp [put_apply, kept]
    · spot_changes
    · simp only [Slots, insertSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]

/-- An inline script of 28 bytes has no room. -/
theorem insertFull (code : Linked p m) (room : StackRoom p 4160 64 0 sp)
    (top : r 4 = sp + 56#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 56#64) 8 = back)
    (dst : r 7 = obj) (at_ : r 6 = obj + word 28) (byte : r 2 = src)
    (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 28) :
    CheckedArrives p ⟨insert + 0, r, f, m, fs⟩ (fun t => ∃ heap,
      InsertGrow p m g sp fs guard back obj src 28 t heap) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := 28) (by decide)
  have value := Counts.value (n := 28) (by decide)
  have direct := Counts.inline (n := 28) (by decide)
  have distance := Counts.distance obj 28
  have signed := Counts.signed (n := 28) (by decide)
  rw [show word 28 = 28#64 from rfl] at *
  rw [calleeSaved_all] at kept
  x86_walk code ex room [top, dst, at_, byte, field, low, value, direct, signed, Counts.low28,
    distance, StackReads.foreign away, StackReads.foreignTop away, StackReads.foreign gap,
    StackReads.foreignTop gap, beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq]; rfl, ?_,
    fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply, kept]
  · spot_changes
  · simp only [Slots, insertSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]

end BtcLean.Impl.ISA.X86.CheckSig
