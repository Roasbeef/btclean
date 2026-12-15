import BtcLean.Impl.ISA.X86.EvalCheckerPopSignature
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDone

/-!
  # CHECKSIG input release replies

  The two vector lengths depend on the original scriptSig. Each
  checked call provides its own sized delete arguments and the
  resolved service consumes the actual link.

  Checked claims:
  * The reply retains the stack object, script, TLS and direction.
  * The only writes are the occupied end and pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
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
variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- A checked deletion of one input vector preserves the stack pointer
in the designated saved register and updates only the end and link. -/
structure InputRelease (v : State) (finish ptr ret : Word) (n saved : Nat)
    (t : State) : Prop where
  /-- The checked call uses the actual vector size and the concrete reply. -/
  via : ∃ pop, CheckedTrace permissions v pop ∧
    AtRelease v.mem v.regs sp v.fsBase (sp + 1984#64) finish ptr ret n saved pop ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete pop.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size ∧
    LibraryEntry pop ret ∧ respond pop = some t ∧ GetOp.Resumes live pop t
  /-- Control resumes at the checked link. -/
  pc : t.pc = ret
  /-- The original interpreter and script registers survive. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The initial thread segment remains intact. -/
  tls : t.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- One saved register addresses the main stack. -/
  stack : t.regs saved = sp + 1984#64
  /-- Only the occupied end and pushed link changed in memory. -/
  mem : t.mem = Eval.Equal.popped v.mem sp (sp + 1984#64) finish ret

/-- The actual sized delete consumes the pushed link and restores
the saved interpreter registers without altering client memory. -/
theorem releaseInput (path : CheckedTrace permissions v pop)
    (edge : AtRelease v.mem v.regs sp v.fsBase (sp + 1984#64) finish ptr ret n saved pop)
    (which : saved ∈ [3, 5, 12, 13, 14, 15]) (user : ret.toNat < 2 ^ 47)
    (df : v.directionFlag = false) (script : v.regs 12 = registers 6) (seg : v.fsBase = 0x6000)
    (image : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete v.mem) :
    ∃ t, InputRelease v finish ptr ret n saved t := by
  obtain ⟨pc, tls, top, bp, arg, stack, _, _, mem⟩ := id edge
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have slot : readLE pop.mem (sp - 8) 8 = ret := by
    rw [mem, Eval.Equal.popped]
    exact Btcd.RiscV.readLE_store64 _ _ _
  have entry := libraryEntry top (path.direction.trans df) slot user
  have abi := VerifyWitness.resume_abi live pop 0
  have keep := abi.2.2.2.1
  refine ⟨VerifyWitness.resume pop 0, ⟨pop, path, edge, Eval.preserve path image ex, ex, entry,
    deleteAt pc, abi⟩, entry.2.2.2.2.1, ⟨?_, (keep 5 (by decide)).trans bp,
    (keep 12 (by decide)).trans (arg.trans script)⟩, tls.trans seg,
    (VerifyWitness.resume_direction ..).1, (keep _ which).trans stack, mem⟩
  rw [abi.2.1, top]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
