import BtcLean.Impl.ISA.X86.VerifyZeroKeyPrefix
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanData
import BtcLean.Impl.ISA.X86.VerifyUnlockBoolean

/-!
  # Selecting the exact OP_EQUALVERIFY result

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The comparison bit selects the proper Boolean representation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

variable {u w : State}

/-- The two-item prefix takes the checked spare-capacity path,
selecting the true vector precisely for the matching key hash. -/
theorem ZeroKeyOperands.select [supplied : Core.CallerMemory (BitVec 64)]
    (h : ZeroKeyOperands hash signature array fresh v out u)
    (start : AtZeroKeyEqualVerify hash signature array fresh call result v)
    (size : hash.length = 20) :
    ∃ w, Selected (decide (Hash160.hash160 [] = hash)) array u w := by
  obtain ⟨_, _, _, _, _, handler⟩ := start.1
  obtain ⟨source, image, _, arg⟩ := handler.loaded size h.reads
  obtain ⟨_, _, second⟩ := h.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 17868 42
  have fetch := region_span ex (by decide +kernel : 17868 + 42 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.select_eq] at text fetch
  have bit : (u.regs 13).truncate 8 = if decide (Hash160.hash160 [] = hash) then 1 else 0 :=
    by simpa using h.equal
  have run := Eval.Equal.selectVector (f := u.flags) (fs := u.fsBase) _ text rfl fetch
    second.regs.2.1 second.stack arg h.stack.header bit (readable (by decide))
    (readable (by decide))
  rw [show coreAMD64EvalScriptBase + 17868#64 + 0 = u.pc from h.pc.symm] at run
  obtain ⟨_, w, path, pc, mem, seg, top, bp, script, saved, slot, src⟩ := run
  refine ⟨w, path, pc, mem, ⟨top.trans second.regs.1, bp.trans second.regs.2.1,
    script.trans second.regs.2.2⟩, seg.trans second.tls, path.direction.trans second.direction,
    slot, src, ?_, ?_, ?_⟩
  · rw [saved, bit]
  · rw [mem]
    exact (source.globals size).1
  rw [mem]
  exact (source.globals size).2

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
