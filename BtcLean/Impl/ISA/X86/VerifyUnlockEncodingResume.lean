import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingFree

/-!
  # Restoring the deletion count after free

  The deterministic fixture releases only the allocated signature
  buffer at the observed call. It returns with unmodified memory.
  The caller reloads the spilled count rather than consuming a
  return value from free.

  Checked claims:
  * The concrete service resumes at +846 with the saved registers.
  * Reloading four bytes recovers zero or one at the common +563 test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- A successful free of the one reserved signature allocation at
this site preserves memory and returns through the actual link. -/
def signatureFree (s : State) : Option State :=
  if s.pc = freePC ∧ s.regs 7 = signatureBuffer ∧
      readLE s.mem (s.regs 4) 8 = coreAMD64EvalCheckSigBase + 846 then
    some (VerifyWitness.resume s 0)
  else none

/-- Only the child stack interval and the four-byte deletion spill
can change before the actual signature encoding tests. -/
def EncodingReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead findScratch 288 a k → DisjointRead (helperSP + 8) 4 a k →
    readLE heap a k = readLE m a k

/-- The resolved release retains every read outside the call frame
and the stored count, including the original checker and script. -/
theorem FreeEntry.read (call : FreeEntry array ptr address signature key s stub) :
    EncodingReads s.mem stub.mem := by
  intro a k child count
  have link : DisjointRead (helperSP - 8) 8 a k := child.storeField 280 8 (by decide)
  rw [call.mem, link.read_store, count.read_store]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For the admitted deletion count, the real return link and the
preserved four-byte spill give the exact value tested at +563. -/
theorem FreeEntry.resume (call : FreeEntry array ptr address signature key s stub)
    (source : Source hash s.mem) (size : hash.length = 20)
    (count : s.regs 0 = word n) (bound : n ≤ 1) :
    ∃ back t, signatureFree stub = some back ∧ GetOp.Resumes (fun _ => True) stub back ∧
      CheckedTrace permissions back t ∧ t.pc = coreAMD64EvalCheckSigBase + 563 ∧
      t.regs 4 = helperSP ∧ t.fsBase = s.fsBase ∧ t.directionFlag = false ∧
      EncodingReads s.mem t.mem ∧ t.regs 0 = word n ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j := by
  let back := VerifyWitness.resume stub 0
  have reply : signatureFree stub = some back :=
    ite_eq_left ⟨call.pc, call.arg, call.link.2.2⟩
  have abi : GetOp.Resumes (fun _ => True) stub back := VerifyWitness.resume_abi _ _ _
  have rsp : back.regs 4 = helperSP := by rw [abi.2.1, call.frame.1]; rfl
  have reloadPC := abi.1.trans call.link.2.2
  have spill : readLE stub.mem (helperSP + 8) 4 = word n := by
    rw [call.mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32, count]
    exact (Spend.signatureWord (by omega)).1
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  have code := Eval.preserve call.trace (source.checkSigCode size) ex
  obtain ⟨_, t, path, target, tls, mem, top, ax, kept⟩ :=
    reload (f := back.flags) (fs := back.fsBase) (m := back.mem)
      code ex rsp
      (readable (by decide)) spill bound
  rw [← reloadPC] at path
  have run : CheckedTrace permissions back t := path
  refine ⟨back, t, reply, abi, run, target, top, tls.trans (abi.2.2.1.trans call.tls),
    run.direction.trans (VerifyWitness.resume_direction _ _).1, ?_, ax,
    fun j hj => (kept j hj).trans ((abi.2.2.2.1 j hj).trans (call.kept j hj))⟩
  rw [mem]
  exact call.read

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
