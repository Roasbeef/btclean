import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualImport
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualRequest

/-!
  # The selected comparison request

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The linked CALL passes both 20-byte vectors to the comparison import.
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

/-- The four-item handler reaches the resolved import through the
loaded table, passing the actual bounds of the last two items. -/
theorem AtZeroKeyEqualVerify.request [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtZeroKeyEqualVerify hash signature array fresh call result v)
    (size : hash.length = 20) : ∃ invoked, CompareCall array fresh v invoked := by
  obtain ⟨checked, next, entry, _, _, reached⟩ := h.1
  have main := reached.read.frame.main
  have obj : readLE v.mem (sp + 160#64) 8 = sp + 1984#64 := by
    have gap : DisjointRead (sp + 100#64) 4 (sp + 160#64) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [reached.mem, Eval.charge, gap.read_store, main]
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have slots : UserSpan permissions.readable array 96 := reached.stack.storage.2.2.1.2.1
  have left := h.2.2.1.1
  have right := h.2.2.2.1.1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at left
  rw [size, show word 20 = 20 from rfl] at right
  have image := Eval.preserve reached.route reached.read.frame.image ex
  have run := Eval.Equal.request (f := v.flags) (fs := v.fsBase) image ex
    reached.regs.1 reached.regs.2.1 (readable (by decide)) (writable (by decide) (by decide))
    obj (readable (by decide)) reached.stack.header slots left right
  rw [← reached.pc] at run
  obtain ⟨_, stub, path, pc, seg, top, basePtr, script, df, last, first, lhs, rhs, len,
    link⟩ := run
  obtain ⟨text, slot⟩ := reached.comparison size path link
  have jump := Eval.Equal.throughStub (f := stub.flags) (fs := stub.fsBase) (r := stub.regs)
    text (executable (by decide) (by decide)) (readable (by decide)) slot (by decide)
  rw [show coreAMD64MemcmpPLTBase + 0 = coreAMD64MemcmpPLTBase from rfl, ← pc] at jump
  obtain ⟨_, invoked, through, rfl⟩ := jump
  exact ⟨_, ⟨stub, path, pc, through⟩, rfl, seg.trans reached.tls, top, basePtr,
    script.trans reached.regs.2.2, df, last, first, lhs, rhs, len, link⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
