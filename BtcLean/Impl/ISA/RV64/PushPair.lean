import BtcLean.Impl.ISA.RV64.LogPair
import BtcLean.Impl.ISA.RV64.CursorEntry
import BtcLean.Impl.ISA.LiveError
import BtcLean.Impl.ISA.Push

/-!
  # Two consecutive barrier calls for RV64 push tokens

  The first call can fill the buffer exactly. The second then has
  to start at the exclusive end and take the flush path. Its contract
  uses the cursor returned by the first call, even after a refill.

  Checked claims:
  * The opcode reservation reaches its join with the caller frame
    intact and establishes the premise for the next reservation.
  * The data reservation reaches the backing pointer store. That
    store and the return restore the caller and publish the pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Next.Pair

open BtcLean.Impl.Btcd.RiscV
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
    (m : Memory) (sp g machine p start limit : Word) (kind : PointerUpdate) : Prop :=
  Mapped btcdRV64GCWriteBarrier2TrampolineBase btcdRV64GCWriteBarrier2Trampoline m ∧
  ∃ live, Available false respond guard live machine p start limit m sp g (link kind)

/-- Both calls use the same processor and limit. The second call only
requires service after the opcode pair has been written and the caller
has installed the record and both slice bounds. -/
def Two (respond : State → Option State) (guard : Word → Prop) (prefixed : Bool)
    (m : Memory) (sp g tok ptr : Word) (n remaining : Nat) : Prop :=
  ∃ machine p start limit,
    Reservation respond guard m sp g machine p start limit (opcode prefixed) ∧
    ∀ out, Keeps guard m out →
      Recorded out p (selected false p start limit) [ptr, readLE m (tok + 40) 8] →
      Reservation respond guard (header out tok ptr n remaining) sp g machine p
        (selected false p start limit + 16) limit (payload prefixed)

variable {respond : State → Option State} {guard : Word → Prop}
  {n remaining : Nat} {machine p start limit : Word}

/-- After logging the new opcode and the overwritten pointer, the
linked code reaches the store with the right cursor for the next call. -/
theorem first (r : Nat → Word) (m : Memory) (prefixed : Bool)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Span guard btcdRV64NextBase btcdRV64Next.size)
    (ready : Two respond guard prefixed m (r 2) (r 27) (r 10)
      (incoming r (opcode prefixed)) n remaining) :
    ∃ t, Through step (Barrier.FlushCall respond) ⟨branch (opcode prefixed), r, m⟩ t ∧
      t.pc = joinPC (opcode prefixed) ∧ Keeps guard m t.mem ∧
      Retains (staged r m (opcode prefixed)) t.regs ∧
      ∃ machine p cursor limit, Reservation respond guard
        (header t.mem (r 10) (incoming r (opcode prefixed)) n remaining)
        (r 2) (r 27) machine p cursor limit (payload prefixed) := by
  obtain ⟨mach, proc, beginPtr, stop, ⟨jump, live, site⟩, next⟩ := ready
  obtain ⟨t, path, pc, keep, words, regs⟩ :=
    log r m (opcode prefixed) mapped code jump site
  refine ⟨t, path, pc, keep, regs, _, _, _, _, next t.mem keep ?_⟩
  cases prefixed <;> exact words

/-- The linked code writes the backing address and restores the caller. -/
theorem finish (r : Nat → Word) (m : Memory) (prefixed : Bool) (ra sp : Word)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨joinPC (payload prefixed), r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = store64 m (r 10 + 48) (incoming r (payload prefixed))) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  let addr := incoming r (payload prefixed)
  have last := mapped_store (off := 48) (n := 8) (v := addr) text (by decide) mapped
  have back := ((slot.storeField 48 8 (by decide)).read_store m addr).trans saved
  cases prefixed
  case' false => change Finishes ⟨btcdRV64NextBase + 334, r, m⟩ _
  case' true => change Finishes ⟨btcdRV64NextBase + 884, r, m⟩ _
  all_goals
    rv_block mapped
    rv_block last
    rw [stack, restored]
    erw [back, aligned]
    exact ⟨rfl, rfl, rfl, trivial, trivial, rfl⟩

section

variable (r : Nat → Word) (m : Memory) (prefixed : Bool) (ra sp : Word)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Span guard btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (stack : r 2 = frame sp)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (back : Span guard (frame sp) 8)
    (ready : Reservation respond guard m (r 2) (r 27) machine p start limit (payload prefixed))

include r m prefixed ra sp mapped code text slot stack saved aligned back ready

/-- If the barrier protects the receiver, its last store leaves the
second reservation's cursor in bounds. -/
theorem second_cursor :
    Run (Barrier.FlushCall respond) ⟨branch (payload prefixed), r, m⟩ (fun t =>
      (t.pc = ra ∧ t.regs 1 = ra ∧
       t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       Keeps guard (store64 m (r 10 + 48) (incoming r (payload prefixed))) t.mem) ∧
      (Span guard (r 10) 88 → CursorAfter (fun a => Span guard a 8) m t.mem (r 27))) := by
  obtain ⟨jump, live, site⟩ := ready
  obtain ⟨⟨pc, u, out⟩, path, eq, keep, logged, regs⟩ :=
    log r m (payload prefixed) mapped code jump site
  dsimp only at eq keep logged regs
  subst pc
  have receiver : u 10 = r 10 := by
    cases prefixed <;> exact regs 10 (by decide) (by decide) (by decide)
  have rsp : u 2 = r 2 := by
    cases prefixed <;> exact regs 2 (by decide) (by decide) (by decide)
  have thread : u 27 = r 27 := by
    cases prefixed <;> exact regs 27 (by decide) (by decide) (by decide)
  have ptr : incoming u (payload prefixed) = incoming r (payload prefixed) := by
    cases prefixed
    · exact regs 6 (by decide) (by decide) (by decide)
    · exact regs 9 (by decide) (by decide) (by decide)
  have done := finish u out prefixed ra sp (keep.mapped code mapped)
    (receiver.symm ▸ text) (receiver.symm ▸ slot) (rsp.trans stack)
    ((keep.read back).trans saved) aligned
  apply WithCalls.prepend path
  apply WithCalls.map (run_of_finishes done)
  rintro t ⟨exit, raEq, endSP, g, ok, mem⟩
  refine ⟨⟨exit, raEq, endSP, g.trans thread, ok, ?_⟩, ?_⟩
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
    Run (Barrier.FlushCall respond) ⟨branch (payload prefixed), r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Keeps guard (store64 m (r 10 + 48) (incoming r (payload prefixed))) t.mem) := by
  apply WithCalls.map (second_cursor r m prefixed ra sp mapped code text slot stack saved
    aligned back ready)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next.Pair
