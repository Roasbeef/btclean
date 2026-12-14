import BtcLean.Impl.ISA.X86.VerifyUnlockPoolHash
import BtcLean.Impl.ISA.X86.VerifySequencePoolInsert

/-!
  # The x86-64 digest allocation after OP_DUP

  The checked growth trace identifies the four-slot array and
  third payload. Both the unlocking reader and OP_DUP temporary
  have been released. The allocator may reuse the 20-byte reader
  slot without overlapping any live stack item.

  Checked claims:
  * The slot is fresh for the reached caller, all three payloads
    and the complete array including its unused fourth slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open Core.SequencePool (reader payload reader_fresh)
open Core.StackItems (withRegion)

variable {stack array fresh : Word} {t : State} {n : Nat}

/-- After a full two-item growth, the returned array and payload
occupy their deterministic slots and the counter is three. -/
theorem afterDup {keep : Word → Prop} (ready : Supply v.mem 2) (limit : n ≤ 520)
    (calls : Eval.Dup.HandlerCalls permissions keep respond 0 move sp low 0x6000 stack
      old address array fresh n v t 2) :
    array = headers 4 ∧ fresh = payload 2 ∧ Supply t.mem 3 := by
  obtain ⟨buf, u, back, ⟨start, copy, _, _, via⟩, ⟨call, out, ⟨path, pc, _⟩,
    reply, _, next⟩, last⟩ := calls
  have init := (Dup.prepared ready limit copy).2
  obtain ⟨h, item, full⟩ := init.grew (by decide) via
  exact ⟨h, item, ((full.path path).delete pc reply).path (next.trans last)⟩

/-- The digest slot is disjoint from the caller, inherited items,
fresh key copy and all four stack headers after temporary release. -/
theorem digestSpace {first second : Script.Token}
    (init : Supply m 0) (seq : Spend.PushSequence sig [first, second])
    (path : DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data stop registers .unknown m sig tail old 2
        [(ptr, first.data), (address, second.data)] v)
    (copy : CopiedKey permissions live respond 0 move sp low 0x6000 0xc0ffee data stop
      registers m tail first.data second.data old ptr address array fresh v t) :
    let items := [(ptr, first.data), (address, second.data), (fresh, second.data)]
    StackCopy.DataAllocation (withRegion (withItems live items) array 96) permissions
      (reader 20) 20 ∧ Supply t.mem 3 := by
  obtain ⟨_, prior, ready⟩ := inherited init seq (by simp) path
  obtain ⟨_, _, _, _, calls, _⟩ := copy
  have bound := (seq.bounds second (by simp)).2
  obtain ⟨rfl, rfl, next⟩ := afterDup ready bound calls
  have all := prior.append (by simp) bound
  have keep := all.belowReader (count := 4) (by simp) (by decide)
  exact ⟨reader_fresh (cap := 0) access keep (by decide) (by decide) (by decide), next⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
