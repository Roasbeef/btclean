import BtcLean.Impl.ISA.RV64.EvalDupLoop

/-!
  # A full RV64 OP_DUP step with a nonempty suffix

  A full header array grows when the interpreter duplicates
  the top item. The trace follows the allocation, the copy
  into the temporary, the growth helper, both releases and
  the next iteration of the opcode loop.

  Checked claims:
  * The allocation and return preserve s5 and the four signature inputs.
  * The next iteration has the old items followed by a fresh
    copy, an advanced cursor and one charged operation.
  * The unread suffix is unchanged, including its first byte.
  * The active condition, mask and reader are ready for the next opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

variable {heap out saved : Memory} {items : StackItems.Items} {count : Nat}

variable {i : Nat} {tail : List UInt8}

open Payload.Sequence (Store retained retainedCaller)
variable {dest addr : Word} {v : State}

variable {op : UInt8}

/-- The checked handler calls the growth helper, releases its
temporary and continues to the next iteration of the same script. -/
def Step (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp array buf dest addr : Word) (items : StackItems.Items)
    (bytes : List UInt8) (s w : State) : Prop :=
  ∃ ptr t u back, ToGrowth p (protect live items array items.length)
      response base fn sp buf ptr bytes.length s t ∧
    Payload.Full.Calls p (retain live items ptr bytes.length) response base fn sp array
      dest ptr addr items.length bytes.length t u ∧
    ViaDelete p (retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length))
      response base sp ptr bytes.length u back ∧
    CheckedTrace p back w

/-- Only the allocations, copies and releases on the actual path
from OP_DUP entry require runtime responses. -/
def Services (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp stack array buf : Word) (items : StackItems.Items)
    (bytes : List UInt8) (s : State) : Prop :=
  let all := protect live items array items.length
  Allocate p all response base sp bytes.length s ∧
    (1 < bytes.length → Memmove.Runtime p all fn response) ∧
    ∀ ptr t, ToGrowth p all response base fn sp buf ptr bytes.length s t →
      Payload.AppendRuntime p (retain live items ptr bytes.length) response base fn sp
        array ptr bytes.length t items.length ∧
      ∀ dest addr u, Payload.Full.Calls p (retain live items ptr bytes.length)
          response base fn sp array dest ptr addr items.length bytes.length t u →
        Store p live u.mem stack (items ++ [(addr, bytes)]) dest (2 * items.length)
          ptr bytes.length →
        Releases p (retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length))
          response base sp ptr bytes.length u

/-- With an occupied full array below the depth limit and another
opcode to read, OP_DUP reaches the loop with an independent copy,
the original items, the entire remaining script, position one and
the reader fields and the same inputs for the signature check. -/
theorem Prefix.step
    (prefixRun : Prefix p m r (bias + coreRV64EvalScriptBase) sp guard canary data stop s)
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: op :: tail))
    (entries : Inherited p live s.mem r items array (i + 1))
    (size : items.length = i + 1) (room : items.length < 1000)
    (last : items[i]? = some (buf, bytes))
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ s)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Services p live response (bias + coreRV64EvalScriptBase) fn sp (r 10)
      array buf items bytes s) (carry : Bool := false) :
    let base := bias + coreRV64EvalScriptBase
    ∃ dest addr w, Step p live response base fn sp array buf dest addr items bytes s w ∧
      w.pc = base + 372 ∧ Live r sp w.regs ∧ w.regs 22 = 0 ∧ w.regs 23 = word 1 ∧
      w.regs 27 = stop ∧ readLE w.mem (sp + 208) 8 = data + 1 ∧
      readLE w.mem (sp + 72) 8 = 1 ∧ ScriptRange w.mem (data + 1) stop (op :: tail) ∧
      Inherited p live w.mem r (items ++ [(addr, bytes)]) dest (2 * items.length) ∧
      (∃ saved, ExitFrame p saved w.mem base sp guard canary r) ∧
      Payload.CopiedReads live r sp m w.mem ∧
      Waiting base sp (data + 1) stop 1 1 r w ∧ readLE w.mem (sp + 64) 8 = enabledMask ∧
      WithInputs carry (Payload.Sequence.Images p live m w.mem)
        (w.regs 21 = s.regs 21 ∧ SigKept sp s.mem w.mem) := by
  obtain ⟨alloc, move, grow⟩ := runtime
  rw [size] at alloc move
  obtain ⟨ptr, t, run, call, saved, counted, _, kept⟩ :=
    prefixRun.call ctx entries size room.le last pos bound path lib alloc move
  obtain ⟨insert, free⟩ := grow ptr t run
  obtain ⟨dest, addr, u, calls, slots, fresh, grown⟩ := call.insert ctx pos bound lib insert
  obtain ⟨store, head, keep⟩ := call.stored ctx pos slots fresh grown
  obtain ⟨back, v, freed, trace, pc, held, intact, image⟩ :=
    call.discard ctx calls grown head (free dest addr u calls store)
  obtain ⟨_, _, _, _, version, index, active, _⟩ := prefixRun.1
  obtain ⟨w, loop, atLoop, same, regs, advanced, endPtr, cursor, count, suffix,
      stack, exit, stay, fixed⟩ :=
    call.loop ctx room ((saved 23 (by decide)).trans index) pc counted store keep held intact image
  have ver := (fixed 22 (by decide)).trans ((saved 22 (by decide)).trans version)
  have flag := (fixed 24 (by decide)).trans ((saved 24 (by decide)).trans active)
  have prior : Heap.Preserved live (sp + 648) 24 s.mem t.mem :=
    fun _ _ span => kept _ _ (protectSpan span)
  have field (off : Word) (small : off.toNat + 8 ≤ 648) :
      readLE w.mem (sp + off) 8 = readLE s.mem (sp + off) 8 :=
    (Eval.Copy.slot stay ctx.copy.reserved off (by omega)).trans
      (slotRead prior ctx.env.caller off (by omega) (.inl small))
  have args : w.regs 21 = s.regs 21 ∧ SigKept sp s.mem w.mem :=
    ⟨(fixed 21 (by decide)).trans (saved 21 (by decide)), field 48 (by decide),
      field 56 (by decide), field 80 (by decide), field 88 (by decide)⟩
  obtain ⟨_, _, _, depth, _, minimal, mask, ⟨a, b, c⟩, ⟨start, finish, limit⟩⟩ := prefixRun
  obtain ⟨origin, frame⟩ := exit
  refine ⟨dest, addr, w, ⟨ptr, t, u, back, run, calls, freed, trace.trans loop⟩, atLoop,
    regs, ver, advanced, endPtr, cursor, count, suffix, stack, ⟨origin, frame⟩, ?_,
    ⟨atLoop, regs, ver, advanced, flag, endPtr,
      ⟨(field _ (by decide)).trans a, (field _ (by decide)).trans b, (field _ (by decide)).trans c⟩,
      (field _ (by decide)).trans depth, count, (field _ (by decide)).trans minimal, cursor,
      ⟨(field _ (by decide)).trans start, ?_, ?_⟩, frame.alt, frame.last⟩,
    (field _ (by decide)).trans mask, WithInputs.intro ?_ args⟩
  · intro a k span low high away
    exact (stay a k span low away).trans (call.prior a k span low high away)
  · rw [BitVec.add_assoc] at finish ⊢
    exact (field _ (by decide)).trans finish
  · rw [BitVec.add_assoc] at limit ⊢
    exact (field _ (by decide)).trans limit
  intro loc code old exec span
  rw [same]
  have previous := calls.mapped (call.images old exec span) exec
    (Payload.Sequence.retainedSpan span)
  exact intact.mapped (retainedCaller _ _ _ span (writableApart ctx.copy.copy.write exec.2))
    previous

end BtcLean.Impl.ISA.RV64.Eval.Dup
