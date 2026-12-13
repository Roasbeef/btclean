import BtcLean.Impl.ISA.X86.LogPair
import BtcLean.Impl.ISA.X86.CursorEntry
import BtcLean.Impl.ISA.LiveError
import BtcLean.Impl.ISA.Push

/-!
  # Two consecutive barrier calls for x86-64 push tokens

  The first call can fill the buffer exactly. The second then has
  to start at the exclusive end and take the flush path. Its contract
  uses the cursor returned by the first call, even after a refill.

  Checked claims:
  * The opcode reservation reaches its join with the caller frame
    intact and establishes the premise for the next reservation.
  * The data reservation reaches the backing pointer store. That
    store and the return restore the caller and publish the pointer.
-/

namespace BtcLean.Impl.ISA.X86.Next.Pair

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead Memory readLE readLE_store64 store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected CursorAfter)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The first pointer of a push is the opcode record. -/
def opcode (prefixed : Bool) : PointerUpdate :=
  if prefixed then .prefixOpcode else .directOpcode

/-- The second pointer is the data slice's backing address. -/
def payload (prefixed : Bool) : PointerUpdate :=
  if prefixed then .prefixData else .directData

/-- The exact heap before the backing pointer's barrier test. -/
def header (m : Memory) (tok ptr : Word) (n remaining : Nat) : Memory :=
  setLengths (store64 m (tok + 40) ptr) tok n remaining

/-- A mapped two-word reservation at the given cursor. -/
def Reservation (respond : State → Option State) (guard : Word → Prop)
    (m : Memory) (sp g fs machine p start limit : Word) (kind : PointerUpdate) : Prop :=
  ∃ live, Available false respond guard live machine p start limit m sp g (link kind) fs

/-- Both calls use the same processor and limit. The second call only
requires service after the opcode pair has been written and the caller
has installed the record and both slice bounds. -/
def Two (respond : State → Option State) (guard : Word → Prop) (prefixed : Bool)
    (m : Memory) (sp g fs tok ptr : Word) (n remaining : Nat) : Prop :=
  ∃ machine p start limit,
    Reservation respond guard m sp g fs machine p start limit (opcode prefixed) ∧
    ∀ out, Keeps guard m out →
      Recorded out p (selected false p start limit) [ptr, readLE m (tok + 40) 8] →
      Reservation respond guard (header out tok ptr n remaining) sp g fs machine p
        (selected false p start limit + 16) limit (payload prefixed)

variable {respond : State → Option State} {guard : Word → Prop}
  {n remaining : Nat} {machine p start limit : Word}

/-- After logging the new opcode and the overwritten pointer, the
linked code reaches the store with the right cursor for the next call. -/
theorem first (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (prefixed : Bool)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (slot : SavedRecord (opcode prefixed) guard (r 4))
    (ready : Two respond guard prefixed m (r 4) (r 14) fs (r 0)
      (incoming r m (opcode prefixed)) n remaining) :
    ∃ t, Through step (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, f, m, fs⟩ t ∧
      t.pc = joinPC (opcode prefixed) ∧ Keeps guard m t.mem ∧
      Retains (resumeRegs (staged r m (opcode prefixed)) m (opcode prefixed)) t.regs ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      ∃ machine p cursor limit, Reservation respond guard
        (header t.mem (r 0) (incoming r m (opcode prefixed)) n remaining)
        (r 4) (r 14) fs machine p cursor limit (payload prefixed) := by
  obtain ⟨mach, proc, beginPtr, stop, ⟨live, site⟩, next⟩ := ready
  obtain ⟨t, path, pc, keep, words, regs, seg, low, high⟩ :=
    log r f m fs (opcode prefixed) mapped code lo hi slot site
  refine ⟨t, path, pc, keep, regs, seg, low, high, _, _, _, _, next t.mem keep ?_⟩
  cases prefixed <;> exact words

/-- The linked code writes the backing address and restores the caller. -/
theorem finish (r : Nat → Word) (f : Flags) (m : Memory) (prefixed : Bool) (fs ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) :
    Finishes ⟨joinPC (payload prefixed), r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = store64 m (r 0 + 48) (incoming r m (payload prefixed))) := by
  let addr := incoming r m (payload prefixed)
  have last := mapped_store (off := 48) (n := 8) (v := addr) text (by decide) mapped
  have back := ((slot.storeField 48 8 (by decide)).read_store m addr).trans saved
  have pc := ((ret.storeField 48 8 (by decide)).read_store m addr).trans caller
  cases prefixed
  case' false => change Finishes ⟨btcdAMD64NextBase + 323, r, f, m, fs⟩ _
  case' true => change Finishes ⟨btcdAMD64NextBase + 940, r, f, m, fs⟩ _
  all_goals
    x86_block mapped
    simp only [show ∀ w : Word, 0 + w = w from BitVec.zero_add]
    x86_block last
    simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact ⟨pc, trivial, back, rfl⟩

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (prefixed : Bool) (fs ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Span guard btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra)
    (back : Span guard (sp - 8) 8) (linkSlot : Span guard sp 8)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (ready : Reservation respond guard m (r 4) (r 14) fs machine p start limit (payload prefixed))

include r f m prefixed fs ra sp bp mapped code text slot ret stack saved caller back linkSlot
  lo hi ready

/-- If the barrier protects the receiver, its last store leaves the
second reservation's cursor in bounds. -/
theorem second_cursor :
    Run (Barrier.FlushCall respond) ⟨branch (payload prefixed), r, f, m, fs⟩ (fun t =>
      (t.pc = ra ∧ t.regs 4 = sp + 8 ∧
       t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
       t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
       Keeps guard (store64 m (r 0 + 48) (incoming r m (payload prefixed))) t.mem) ∧
      (Span guard (r 0) 88 → CursorAfter (fun a => Span guard a 8) m t.mem (r 14))) := by
  obtain ⟨live, site⟩ := ready
  have slotOK : SavedRecord (payload prefixed) guard (r 4) := by
    cases prefixed <;> intro h <;> contradiction
  obtain ⟨⟨pc, u, flags, out, seg⟩, path, eq, keep, logged, regs, tls, low, high⟩ :=
    log r f m fs (payload prefixed) mapped code lo hi slotOK site
  dsimp only at eq keep logged regs tls low high
  subst pc seg
  have receiver : u 0 = r 0 := by cases prefixed <;> exact regs 0 (by decide) (by decide)
  have rsp : u 4 = r 4 := by cases prefixed <;> exact regs 4 (by decide) (by decide)
  have thread : u 14 = r 14 := by cases prefixed <;> exact regs 14 (by decide) (by decide)
  have ptr : incoming u out (payload prefixed) = incoming r m (payload prefixed) := by
    cases prefixed <;> exact regs 1 (by decide) (by decide)
  have done := finish u flags out prefixed fs ra sp bp (keep.mapped code mapped)
    (receiver.symm ▸ text) (receiver.symm ▸ slot) (receiver.symm ▸ ret) (rsp.trans stack)
    ((keep.read back).trans saved) ((keep.read linkSlot).trans caller)
  apply WithCalls.prepend path
  apply WithCalls.map (run_of_finishes done)
  rintro t ⟨exit, endSP, endBP, g, segEq, l, h, ok, mem⟩
  refine ⟨⟨exit, endSP, endBP, g.trans thread, segEq, l.trans (low.trans lo.symm),
    h.trans (high.trans hi.symm), ok, ?_⟩, ?_⟩
  · rw [mem, receiver, ptr]
    exact keep.store 8 _ _
  · intro obj
    obtain ⟨privateCursor, bound⟩ := site.cursor (out := t.mem)
    apply bound
    rw [mem, receiver]
    exact (((privateCursor.apart obj).flip.storeField 48 8 (by decide)).read_store _ _).trans
      logged.1

/-- The second reservation logs the backing pointer and the overwritten
word before the return. Its only change to protected caller memory is
the backing pointer store. -/
theorem second :
    Run (Barrier.FlushCall respond) ⟨branch (payload prefixed), r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Keeps guard (store64 m (r 0 + 48) (incoming r m (payload prefixed))) t.mem) := by
  apply WithCalls.map (second_cursor r f m prefixed fs ra sp bp mapped code text slot ret
    stack saved caller back linkSlot lo hi ready)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next.Pair
