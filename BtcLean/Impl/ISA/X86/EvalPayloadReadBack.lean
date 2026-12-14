import BtcLean.Impl.ISA.X86.EvalPayloadProtected

/-!
  # The x86-64 interpreter frame after the second reader

  Protected words include the original stack object, the one-element
  allocation and its separately allocated bytes.

  Checked claims:
  * The second call can overwrite its outputs without changing the first item.
  * Both counters, the live caller and the guard remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old : Word} {cap : Nat}
  {loop call : State} {suffix : List UInt8}

/-- The reader cannot change either allocation belonging to the
first item, the caller frame, or the saved loop fields. -/
theorem LoopFrame.after
    (frame : LoopFrame p live r m low sp fs err ret stop fresh ptr bytes heap)
    (env : Inputs p live heap r base sp low fs err canary data k)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (reader : DataAllocation live p buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf bytes.length) fresh)
      p ptr bytes.length)
    (keep : ReadKeeps (withStack live fresh ptr bytes.length) low sp heap out) :
    LoopFrame p live r m low sp fs err ret stop fresh ptr bytes out := by
  have same := keep.prior.slot env.reserved env.copy.depth
  have key := env.copy.key
  have main := env.copy.output
  have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have data : DataAllocation live p ptr bytes.length := freshPrior storage fun _ h => .inl (.inl h)
  obtain ⟨_, elemLive, dataLive⟩ := liveStack reader alloc storage
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · apply frame.saved.after _ (keep.prior.external key.1 key.2.2.2.1 safe)
      (same _ _ (by decide) (by decide) (by decide))
    intro off lo hi
    exact same _ _ (by omega) (by omega) (by omega)
  · simp (disch := decide) only [References, same]
    exact frame.refs
  · rw [same _ _ (by decide) (by decide) (by decide), frame.depth]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.count]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.position]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.active]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.policy]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.last]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.slot]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.stack]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.version]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.one]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.alt]
  · rw [same _ _ (by decide) (by decide) (by decide), frame.endAlt]
  · exact frame.header.after fun i hi =>
      keep.prior.external (main.1.field i 8 hi)
      (main.2.2.2.field i 8 hi) (outside.field i 8 hi)
  · exact frame.item.1.after fun i hi =>
      keep.external (elemLive.field i 8 hi) ((elem.apart env.copy.frame).flip.field i 8 hi)
        ((elem.apart parent).flip.field i 8 hi)
  · intro i hi
    have eq := keep.external (dataLive.field i 1 (by omega))
      ((data.apart env.copy.frame).flip.field i 1 (by omega))
      ((data.apart parent).flip.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (frame.item.2 i hi)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  intro a j region away
  exact (keep.prior.external region.1 region.2.1 away).trans (frame.prior _ _ region away)

/-- The original item and reader outputs at the checked return link.
Malformed length fields and truncated data use the same reader result. -/
def ReadBack (p : Permissions) (live : Word → Prop)
    (base sp low fs err ret cursor stop buf fresh ptr : Word) (cap : Nat)
    (r : Nat → Word) (bytes suffix : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
  LoopFrame p live r m low sp fs err ret stop fresh ptr bytes t.mem ∧
  ReadResult suffix cursor (readLE t.mem (sp + 184#64) 8)
    (readLE t.mem (sp + 180#64) 4) (t.regs 0) ∧
  DataAllocation (withStack live fresh ptr bytes.length) p buf cap ∧
  Output.Holds t.mem (sp + 288#64) buf (buf + word cap) (Output.payload suffix)

end BtcLean.Impl.ISA.X86.Eval.Payload
