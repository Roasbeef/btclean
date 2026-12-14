import BtcLean.Impl.ISA.X86.EvalPayloadSequenceInputs

/-!
  # The common frame after stack growth or in-place publication

  Growth can clobber the helper frame. The in-place path uses the
  eight-byte spill at +112 and resets its low word to active. Both
  paths preserve the position and the separate byte cursor.

  Checked claims:
  * Either set of effects keeps the live script and caller.
  * With all other inputs held, publication adds exactly one item.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

variable {program : List UInt8} {h : Mark} {dest : Word}

/-- Externally visible effects in the live set are confined to the
helper frame, iterator spill and main vector object. -/
def Updated (live : Word → Prop) (low sp stack : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (low + 16) 120 a n →
    DisjointRead (sp + 112#64) 8 a n → DisjointRead stack 24 a n →
    readLE out a n = readLE m a n

/-- The position, byte cursor and all preserved caller slots avoid the spill. -/
theorem Updated.slot (keep : Updated live low sp (r 7) heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
    (gap : off.toNat + j ≤ 112 ∨ 120 ≤ off.toNat) :
    readLE out (sp + off) j = readLE heap (sp + off) j := by
  apply keep
  · simpa using env.reserved.frame.field off.toNat j fits
  · simpa using ((above env.copy.depth).storeField 16 120 (by decide)).field off.toNat j fits
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num
    omega
  simpa using env.reserved.away.field off.toNat j fits

/-- Protected executable bytes miss each permitted write of either insertion. -/
theorem Updated.mapped {code : Array (BitVec 8)}
    (keep : Updated live low sp (r 7) heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (write : UserSpan p.writable sp 1848)
    (image : Mapped a code heap) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code out := by
  have frame := textAway env.copy.write ex
  have spill := (textAway write ex).storeField 112 8 (by decide)
  have stack := textAway env.copy.output.2.2.1 ex
  intro i hi
  have same := keep _ _ (span.field i 1 hi) (frame.field i 1 hi)
    (spill.field i 1 hi) (stack.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  apply Eq.trans _ (image i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- Publication at either capacity leaves one additional payload at the
specified stack depth, separate from the complete reader buffer. -/
theorem Point.updated {pc fresh site : Word} {currentSize newCount : Nat}
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      pc cursor currentSize bytes s)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r base sp low fs err canary data k)
    (next : t.pc = site) (thread : t.fsBase = fs) (regs : Live sp (r 6) t.regs)
    (keep : Updated live low sp (r 7) s.mem t.mem)
    (active : (readLE t.mem (sp + 112#64) 4).truncate 32 = -1)
    (reader : Output.Holds t.mem (sp + 288#64) buf (buf + word cap) bytes)
    (head : Output.Header t.mem (r 7) fresh (spareSlot fresh (items.length + 1))
      (spareSlot fresh newCount))
    (room : items.length + 1 ≤ newCount)
    (added : Appended p (withBuffer live buf cap) t.mem fresh newCount (items ++ [(ptr, bytes)])) :
    Point p live r m low sp fs err ret stop fresh newCount (items ++ [(ptr, bytes)]) buf cap
      site cursor currentSize bytes t := by
  have same := keep.slot env
  have key := env.copy.key
  have prior := state.storage.reader
  have bufFresh : DataAllocation live p buf cap := freshPrior prior fun _ h => .inl (.inl h)
  refine ⟨next, thread, regs, ?_, Stack.inserted added bufFresh (by simp) (by simpa using room),
    ?_, reader, ?_, ?_, active⟩
  · have external (a : Word) (j : Nat) (region : Numeric.Outside live low (r 7) a j)
        (safe : DisjointRead sp 1848 a j) :=
      keep _ _ region.1 (region.2.1.storeField 16 120 (by decide))
        (safe.storeField 112 8 (by decide)) region.2.2
    exact state.frame.after (fun _ _ fits gap _ _ => same _ _ fits (by omega))
      (external _ _ ⟨key.1, key.2.2.2⟩ prog.caller.2.1)
      external (keep.mapped env prog.write)
  · simpa only [List.length_append, List.length_cons, List.length_nil] using head
  · exact (same _ _ (by decide) (by decide)).trans state.iter
  exact (congrArg (BitVec.truncate 32) (same _ _ (by decide) (by decide))).trans state.position

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
