import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerTruth

/-!
  # Freeing the four-slot array after a sole null CHECKSIG value

  The destructor traverses one occupied slot. Its null start
  skips the payload delete. The allocation still spans four slots,
  so the array delete passes 96 bytes.

  Checked claims:
  * `finishOnlyNull` starts with the reached verifier destructor
    and finishes the checked RET after the single array release.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The first and only null header skips the payload call.
The checked destructor uses the full 96-byte allocation and
returns the false answer to the real caller. -/
theorem finishOnlyNull
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase 0xc0ffee
      0x5000 registers s.mem)
    (pc : s.pc = coreAMD64VerifyScriptBase + 750)
    (leave : Leaving sp array (array + 24) false s.regs)
    (empty : readLE s.mem array 8 = 0)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (slots : DataAllocation live permissions array 96) :
    ∃ back, StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 [] s back ∧
      Returns permissions back (fun t => t.pc = 0x5000 ∧ t.fsBase = s.fsBase ∧
        GetOp.Restored registers t.regs ∧ t.regs 0 = answer false ∧
        Verify.Retained live sp s.mem t.mem) := by
  have ne : array ≠ array + 24 := by
    intro same
    have eq := congrArg (· - array) same
    rw [BitVec.sub_self, BitVec.add_comm array, BitVec.add_sub_cancel] at eq
    exact absurd eq (by decide)
  have read : UserSpan permissions.readable array 96 := slots.1.2.1
  have start := destroyFirst (f := s.flags) (fs := s.fsBase) env.code.1 leave ne
    (by simpa using read.field 0 24 (by decide)) empty env.code.2.1
  have eq : (⟨coreAMD64VerifyScriptBase + 750, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [eq] at start
  obtain ⟨_, t, path, next, fs, mem, state, cursor, _⟩ := start
  obtain ⟨back, deleted, result⟩ :=
    finishStackArray (s := t) (by rw [fs, mem]; exact env) next state cursor
      (by rw [mem]; exact limit) slots (stackReleases (array := array) (count := 4) [] t)
  rw [StackDeleted] at deleted
  obtain ⟨call, req, reply⟩ := deleted
  refine ⟨back, ?_, by rw [fs, mem] at result; exact result⟩
  rw [StackDeleted]
  exact ⟨call, ⟨path.trans req.1, by rw [← fs, ← mem]; exact req.2.1, req.2.2⟩, reply⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
