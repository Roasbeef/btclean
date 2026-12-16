import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEval
import BtcLean.Impl.ISA.X86.VerifyZero
import BtcLean.Impl.ISA.X86.VerifyUnlockFailureCleanup

/-!
  # Testing the returned CHECKSIG zero vector

  The main stack has one item in an allocation of four.
  Both measured pointers are zero, so the verifier decides
  the empty case without a payload read.

  Checked claims:
  * `FalseEval.test` reaches the false branch at +592.
  * `FalseEval.route` sets error 2 and reaches the destructor.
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

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The single empty header produces the false branch at +592
from the reached interpreter return, without reading address zero. -/
theorem FalseEval.test (h : FalseEval hash signature key ptr address array v u t copy deep)
    (size : hash.length = 20) :
    CheckedArrives permissions t
      (TopChoice coreAMD64VerifyScriptBase sp 0x6000 (registers 9) array
        (array + 24) t.mem false) := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have full := h.source.loaded (verifier small) (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)
  have exec : UserSpan permissions.executable coreAMD64VerifyScriptBase
      coreAMD64VerifyScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped full 0 960
  have ex := region_span exec (by decide +kernel : 0 + 960 ≤ coreAMD64VerifyScript.size)
  rw [BitVec.add_zero, ← truthCode_eq] at code ex
  obtain ⟨_, ⟨_, _, top, bp, status, _⟩, rsp, _, rbp, _, _, _, errReg⟩ := h.restored
  rw [top, BitVec.add_assoc] at rsp
  have last := h.head.2.1
  rw [BitVec.add_assoc] at last
  have pos : array + 24 + -24 = array := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
  have next : array + 24 + -16 = array + 8 := by rw [BitVec.add_assoc]; rfl
  have view : Core.ScriptRange t.mem 0 0 [] := ⟨by decide, by decide, by simp⟩
  have read : UserSpan permissions.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
  have element : UserSpan permissions.readable array 96 := h.slots.1.2.1
  have eq : (⟨coreAMD64VerifyScriptBase + 523, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t :=
    by rw [← h.pc, ← h.tls]
  rw [← eq]
  refine topItem code (readable (by decide)) (writable (by decide) (by decide))
    rsp (rbp.trans bp) (errReg.trans status) h.yes h.head.1 last ?_ ?_ ?_
    (by rw [pos]; exact h.item.1) (by rw [next]; exact h.item.2.1) view read ex
  · intro same
    have eq := congrArg (· - array) same
    rw [BitVec.sub_self, BitVec.add_comm array, BitVec.add_sub_cancel] at eq
    exact absurd eq (by decide)
  · rw [pos]
    simpa using element.field 0 8 (by decide)
  · rw [next]
    exact element.field 8 8 (by decide)

/-- The actual verifier sets the false-evaluation code and starts
destruction with one occupied header in the original allocation. -/
theorem FalseEval.route (h : FalseEval hash signature key ptr address array v u t copy deep)
    (size : hash.length = 20) :
    CheckedArrives permissions t (fun s => s.pc = coreAMD64VerifyScriptBase + 750 ∧
      s.fsBase = 0x6000 ∧ Leaving sp array (array + 24) false s.regs ∧
      Routed t.mem s.mem sp (registers 9) 2) := by
  obtain ⟨env, _⟩ := h.source.cleanup h.caller size
  obtain ⟨valid, ⟨pc, rs, flags, mem, seg⟩, path, dest, same, tls, args, stop, start, _⟩ :=
    h.test size
  dsimp only at dest same tls args stop start
  subst pc mem seg
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  obtain ⟨_, s, run, result⟩ :=
    routeFalse (f := flags) (fs := 0x6000) env.code.1 env.access env.write status
      h.caller.2.1 args start stop env.code.2.1
  exact ⟨valid, s, path.trans run, result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
