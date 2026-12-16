import BtcLean.Impl.ISA.X86.VerifyUnlockShaFinalized
import BtcLean.Impl.ISA.X86.EvalHashRipemdCall

/-!
  # The x86-64 RIPEMD constructor entry

  The linked caller switches the receiver after SHA-256 Finalize,
  keeping both the SHA output pointer and the result allocation.

  Checked claims:
  * The checked CALL reaches the constructor with a distinct object.
  * The complete SHA-256 digest of the key remains readable.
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

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

open Eval.Hash (ripemdCode_eq invokeRipemd)

variable {fin ripemd : State}

/-- The linked constructor receives the RIPEMD workspace, while
R14 still selects the SHA-256 bytes read by the following Write. -/
structure RipemdAt (key : List UInt8) (call done ripemd : State) : Prop where
  /-- The path starts at the actual Finalize return. -/
  path : CheckedTrace permissions done ripemd
  /-- The target is the linked RIPEMD constructor. -/
  pc : ripemd.pc = coreAMD64Ripemd160CtorBase
  /-- The constructor bytes agree with the authenticated image. -/
  code : Mapped ripemd.pc coreAMD64Ripemd160Ctor ripemd.mem
  /-- The image is executable in user mode. -/
  exec : UserSpan permissions.executable ripemd.pc coreAMD64Ripemd160Ctor.size
  /-- The call pushed the link to EvalScript+9631. -/
  entry : LibraryEntry ripemd (coreAMD64EvalScriptBase + 9631)
  /-- The interpreter passes the separate RIPEMD object. -/
  receiver : ripemd.regs 7 = sp + 1280#64
  /-- RBX retains the RIPEMD object. -/
  obj : ripemd.regs 3 = ripemd.regs 7
  /-- The caller saves both digest pointers. -/
  saved : ripemd.regs 13 = reader 20 ∧ ripemd.regs 14 = sp + 1712#64
  /-- The thread, frame and script registers remain intact. -/
  regs : ripemd.fsBase = 0x6000 ∧ ripemd.regs 5 = sp + 1840 ∧ ripemd.regs 12 = call.regs 12
  /-- The object is readable and writable. -/
  access : UserSpan permissions.readable (ripemd.regs 7) 96 ∧
    UserSpan permissions.writable (ripemd.regs 7) 96
  /-- The next method can read all 32 input bytes. -/
  read : UserSpan permissions.readable (ripemd.regs 14) 32
  /-- The object and digest input are disjoint. -/
  gap : DisjointRead (ripemd.regs 7) 96 (ripemd.regs 14) 32
  /-- The digest is the SHA-256 of the key passed to the previous Write. -/
  digest : DigestAt ripemd.mem (ripemd.regs 14) key
  /-- All other reads since the SHA-256 Write are framed. -/
  effects : ShaEffects call.mem ripemd.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The instructions following Finalize pass a fresh receiver to the
linked constructor without changing the intermediate digest. -/
theorem Writing.ripemdAt
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (returned : Finalized key scratch call fin done) :
    ∃ ripemd, RipemdAt key call done ripemd := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := returned.effects.keeps.mapped
    (ex.mono fun _ h => permissions.protectedCode _ h.2) h.code
  have code := region_mapped image 9616 15
  have exec := region_span ex (by decide +kernel : 9616 + 15 ≤ coreAMD64EvalScript.size)
  rw [← ripemdCode_eq] at code exec
  have run := invokeRipemd (r := done.regs) (f := done.flags) (fs := done.fsBase)
    code exec returned.top returned.bp (writable (by decide) (by decide)) (by decide)
  rw [← show done.pc = coreAMD64EvalScriptBase + 9616#64 + 0 from returned.pc] at run
  obtain ⟨_, r, path, target, tls, top, arg, obj, bp, script, buf, mid, df, mem⟩ := run
  have pc : r.pc = coreAMD64Ripemd160CtorBase := target
  have effects : ShaEffects call.mem r.mem := by rw [mem]; exact returned.effects.push _
  have clear : r.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact returned.regs.2.2
  have slot : readLE r.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9631 := by
    rw [mem]
    exact Scan.read_eight ..
  refine ⟨r, path, pc, ?_, ?_, libraryEntry top clear slot (by decide), arg, obj.trans arg.symm,
    ⟨buf.trans returned.saved.1, mid.trans returned.saved.2⟩,
    ⟨tls.trans returned.regs.1, bp.trans returned.bp, script.trans returned.regs.2.1⟩,
    ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact (effects.images h.text).ripemdCtor
  · rw [pc]
    exact executable (by decide) (by decide +kernel)
  · rw [arg]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [mid, returned.saved.2]
    exact readable (by decide)
  · rw [arg, mid, returned.saved.2]
    exact separate (by decide) (by decide) (by decide)
  rw [mid, mem]
  apply returned.digest.after (base := sp - 8) (n := 8) (fun _ _ gap => gap.read_store _ _)
  rw [returned.saved.2]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
