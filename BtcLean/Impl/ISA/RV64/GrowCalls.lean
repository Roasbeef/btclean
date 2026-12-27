import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.GrowSize
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.RV64.BufferStage
import BtcLean.Impl.ISA.RV64.GoMove

/-!
  # The runtime calls of bytes.growSlice on RV64

  growSlice asks growslice for an array of bytes without old contents, clears
  the array and then runs a deferred function that asks for a panic. The method
  grow asks makeslice for the first slice of a buffer. These calls belong to
  the Go runtime. This module states their contracts.

  Checked claims:
  * The routine keeps its frame, and it owns the new array.
  * After the calls of memclrNoHeapPointers and memmove the routine still owns
    the array.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- The library serves the append of `n` bytes to a nil slice, if there is room
for the largest new array. growslice does not clear the array, because the
caller overwrites the first `n` bytes. -/
def GrowsBytes (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdRV64GrowSliceBase btcdRV64GrowSlice I start s →
    s.regs 10 = 0 → s.regs 11 = word n → s.regs 12 = 0 → s.regs 13 = word n →
    s.regs 14 = btcdRV64ByteTypeBase → 0 < n → n < 2 ^ 62 →
    Constant p I s.mem (btcdRV64ByteTypeBase, btcdRV64ByteType) →
    (∀ k ≤ rounded n, H.charge k ≤ H.room s.mem) →
    Answers lib s fun t => Back s t ∧ t.regs 11 = word n ∧ ∃ cap, t.regs 12 = word cap ∧
      n ≤ cap ∧ cap ≤ rounded n ∧ New p H (t.regs 10) cap s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 40)] (H.charge cap) s.mem t.mem

/-- The library makes a slice of `n` bytes with the capacity `cap`, if there is
room for it. -/
def MakesBytes (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n cap : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 32 btcdRV64MakeSliceBase btcdRV64MakeSlice I start s →
    s.regs 10 = btcdRV64ByteTypeBase → s.regs 11 = word n → s.regs 12 = word cap → n ≤ cap →
    cap < 2 ^ 62 → Constant p I s.mem (btcdRV64ByteTypeBase, btcdRV64ByteType) →
    H.charge cap ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ New p H (t.regs 10) cap s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] (H.charge cap) s.mem t.mem

/-- The library clears every range that may be written. The range does not hold
the return address of the caller. -/
def Clears (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H 0 8 btcdRV64MemClearBase btcdRV64MemClear I start s →
    Span p.writable (s.regs 10) (s.regs 11).toNat →
    Span (StackArea.mk (s.regs 2) 0 8).Off (s.regs 10) (s.regs 11).toNat →
    Answers lib s fun t => Back s t ∧ Changes [(s.regs 10, (s.regs 11).toNat)] s.mem t.mem

/-- A deferred function asks gorecover for the current panic. The verified runs
have no panic, so the reply is nil. -/
def Recovers (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 8 btcdRV64GoRecoverBase btcdRV64GoRecover I start s →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      GoEffect p writerAssert H (s.regs 2) [] 0 s.mem t.mem

namespace Buffer.Stage

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret o src : Word} {depth d cost n cap size : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {u : State} {post : State → Prop}
  {chunk : List UInt8}

/-- A routine asks for a new array of bytes. -/
theorem grow_bytes (grows : GrowsBytes p lib H d)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (deep : d ≤ depth) (even : ret &&& ~~~1 = ret)
    (desc : Constant p I start (btcdRV64ByteTypeBase, btcdRV64ByteType)) (at10 : u.regs 10 = 0)
    (args : u.regs 11 = word n ∧ u.regs 12 = 0 ∧ u.regs 13 = word n)
    (type : u.regs 14 = btcdRV64ByteTypeBase) (some : 0 < n) (small : n < 2 ^ 62)
    (room : ∀ k ≤ rounded n, cost + H.charge k ≤ H.room first)
    (avoid : Avoid l [(8, 40)] L.top) (fits : 48 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t →
      Stage p H L rs sp g depth I start first l (cost + H.charge cap) t.mem →
      t.regs 11 = word n → t.regs 12 = word cap → n ≤ cap → cap ≤ rounded n →
      New p H (t.regs 10) cap first t.mem → Served p lib post t) : Served p lib post u := by
  have frame := b.kept.frame
  have slots : 48 ≤ L.top := by unfold Layout.top; omega
  refine (grows n I start u (at_.enter frame text deep slots even) at10 args.1 args.2.1
    args.2.2 type some small ⟨desc.1, desc.2.1, by rw [at_.mem]; exact desc.now frame⟩
    fun k le => by
      have := room k le
      have := b.effect.grown.room
      rw [at_.mem]
      omega).run fun t ⟨back, t11, cap, t12, le, most, new, effect⟩ => ?_
  refine next t cap (at_.back back)
    (b.change (at_.seen (qs := []) effect) nofun nofun avoid fits) t11 t12 le
    most ?_
  rw [at_.mem] at new
  exact new.before b.effect.grown

/-- A routine asks for a new slice of bytes. -/
theorem make_bytes (makes : MakesBytes p lib H d)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64MakeSliceBase ret sp g m u)
    (text : Linked p I start (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (deep : d ≤ depth) (even : ret &&& ~~~1 = ret)
    (desc : Constant p I start (btcdRV64ByteTypeBase, btcdRV64ByteType))
    (type : u.regs 10 = btcdRV64ByteTypeBase) (args : u.regs 11 = word n ∧ u.regs 12 = word cap)
    (le : n ≤ cap) (small : cap < 2 ^ 62) (room : cost + H.charge cap ≤ H.room first)
    (avoid : Avoid l [(8, 24)] L.top) (fits : 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Stage p H L rs sp g depth I start first l (cost + H.charge cap) t.mem →
      New p H (t.regs 10) cap first t.mem → Served p lib post t) : Served p lib post u := by
  have frame := b.kept.frame
  have slots : 32 ≤ L.top := by unfold Layout.top; omega
  refine (makes n cap I start u (at_.enter frame text deep slots even) type args.1 args.2 le small
    ⟨desc.1, desc.2.1, by rw [at_.mem]; exact desc.now frame⟩ (by
      have := b.effect.grown.room
      rw [at_.mem]
      omega)).run fun t ⟨back, new, effect⟩ => ?_
  refine next t (at_.back back) (b.change (at_.seen (qs := []) effect) nofun nofun avoid fits) ?_
  rw [at_.mem] at new
  exact new.before b.effect.grown

/-- A routine clears the start of an object that was free at its entry. -/
theorem clears (clears : Clears p lib H) (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64MemClearBase ret sp g m u)
    (text : Linked p I start (btcdRV64MemClearBase, btcdRV64MemClear))
    (even : ret &&& ~~~1 = ret) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (at10 : u.regs 10 = o)
    (count : (u.regs 11).toNat ≤ size)
    (next : ∀ t, Runs ret sp g t → Stage p H L rs sp g depth I start first l cost t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I o size t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.kept.frame
  have slots : 8 ≤ L.top := by unfold Layout.top; omega
  have part {q : Word → Prop} (all : Span q o size) : Span q (u.regs 10) (u.regs 11).toNat := by
    rw [at10]
    exact ⟨by have := all.1; omega, fun i hi => all.2 i (by omega)⟩
  have off := (own.enter frame (d := 0) (top := 8) (Nat.zero_le _) slots).off
  refine (clears I start u (at_.enter frame text (Nat.zero_le _) slots even) (part own.write)
    (by rw [at_.run.stack]; exact part off)).run fun t ⟨back, writes⟩ => ?_
  have writes : Changes [(o, size)] m t.mem := fun x out => by
    rw [at_.mem] at writes
    refine writes x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    have := out _ (.head _)
    dsimp only at this ⊢
    rw [at10]
    omega
  exact next t (at_.back back) (b.object own free writes)
    (own.after (own.own (C := writerAssert) (List.mem_singleton_self _) writes).grown)

/-- A routine asks for the current panic. -/
theorem recovers (recovers : Recovers p lib H d)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64GoRecoverBase ret sp g m u)
    (text : Linked p I start (btcdRV64GoRecoverBase, btcdRV64GoRecover)) (deep : d ≤ depth)
    (even : ret &&& ~~~1 = ret)
    (next : ∀ t, Runs ret sp g t → Stage p H L rs sp g depth I start first l cost t.mem →
      t.regs 10 = 0 → Served p lib post t) : Served p lib post u := by
  have slots : 8 ≤ L.top := by unfold Layout.top; omega
  refine (recovers I start u (at_.enter b.kept.frame text deep slots even)).run
    fun t ⟨back, zero, effect⟩ => ?_
  rw [at_.run.stack, at_.mem] at effect
  exact next t (at_.back back) (b.step effect nofun nofun) zero

/-- A routine copies bytes to the start of an object that was free at its
entry. -/
theorem copy (moves : Moves p lib) (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove))
    (even : ret &&& ~~~1 = ret) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (at10 : u.regs 10 = o)
    (at11 : u.regs 11 = src) (at12 : u.regs 12 = word chunk.length)
    (fits : chunk.length ≤ size) (narrow : size < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m src chunk.length) (bytes : Stored src chunk m)
    (next : ∀ t, Runs ret sp g t → Stage p H L rs sp g depth I start first l cost t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I o size t.mem → Stored o chunk t.mem →
      Served p lib post t) : Served p lib post u := by
  have count : (u.regs 12).toNat = chunk.length := by
    rw [at12, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine moves.run ⟨at_.run.pc, by rw [at_.mem]; exact text.now b.kept.frame,
    by rw [at_.link]; exact even, by rw [at11, count]; exact source.1, by
      rw [at10, count]
      exact ⟨by have := own.write.1; omega, fun i hi => own.write.2 i (by omega)⟩⟩
    fun t reply => ?_
  have mem := reply.mem
  rw [at_.mem, at10, at11] at mem
  have writes : Changes [(o, size)] m t.mem := by
    have moved := LegacyBuffer.move_frame m o src (u.regs 12)
    rw [count, ← mem] at moved
    refine Changes.framed (fun a k gap => moved a k fun i hi => ?_) (List.mem_singleton_self _)
    have := gap i hi
    omega
  refine next t (at_.back ⟨reply.pc, reply.stack, reply.thread⟩) (b.object own free writes)
    (own.after (own.own (C := writerAssert) (List.mem_singleton_self _) writes).grown) ?_
  rw [mem]
  have whole := LegacyBuffer.move_append (pre := []) (dst := o)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) bytes count (by simpa using by omega)
  rwa [List.length_nil, show o + word 0 = o from BitVec.add_zero o] at whole

end Buffer.Stage

end BtcLean.Impl.ISA.RV64
