import BtcLean.Impl.ISA.X86.EvalLegacyAllCall
import BtcLean.Impl.ISA.X86.EvalLegacyAllSetup
import BtcLean.Impl.ISA.X86.VerifyUnlockAllImages

/-!
  # The x86-64 SIGHASH_ALL constructor call

  The two method words are recovered at the preceding decision.
  The full method 1 selects the ordinary writer with all inputs.
  Its clear and linked CALL use the reached register state.

  Checked claims:
  * A checked trace reaches the constructor with the local context.
  * The selected script, transaction and index stay in their saved registers.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- The local SHA-256 receiver lives immediately below the saved guard. -/
def writerContext : Word := hashSP + 624

/-- The two nested CALLs share this stack address. -/
def writerLink : Word := hashSP - 8

/-- The transaction version occupies a four-byte temporary. -/
def versionCell : Word := hashSP + 140

/-- The two method-dependent stores, receiver clear and return link. -/
def writerMemory (m : Memory) : Memory :=
  allCallFrame (repeatWord (allLocal m hashSP) writerContext 13 0)
    coreAMD64SignatureHashBase hashSP

/-- The ordinary path through the first call from SignatureHash. -/
structure WriterCtor (d ctor : State) : Prop where
  /-- These instructions are checked from the actual decision. -/
  path : CheckedTrace permissions d ctor
  /-- The call targets the linked SHA-256 constructor. -/
  pc : ctor.pc = coreAMD64Sha256CtorBase
  /-- The link lies below the caller frame. -/
  top : ctor.regs 4 = writerLink
  /-- The RDI argument and the saved pointer address the same receiver. -/
  receiver : ctor.regs 7 = writerContext ∧ ctor.regs 13 = writerContext
  /-- The ANYONECANPAY flag is clear for method one. -/
  mask : ctor.regs 5 = 0
  /-- The script, index and transaction pointer remain live. -/
  kept : ctor.regs 3 = d.regs 3 ∧ ctor.regs 14 = d.regs 14 ∧ ctor.regs 15 = d.regs 15
  /-- FS and the direction bit still satisfy the calling convention. -/
  thread : ctor.fsBase = 0x6000 ∧ ctor.directionFlag = false
  /-- The memory records the two flags, the cleared context and the return link. -/
  mem : ctor.mem = writerMemory d.mem

/-- The selected method one reaches the mapped constructor with
the same checker arguments as the earlier ordinary hash decision. -/
theorem LegacyDecision.writer
    (h : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d) :
    ∃ ctor, WriterCtor d ctor := by
  obtain ⟨_, _, _, top, _, _, full, tls, df⟩ := h.arguments
  have kind := h.choice.slots.2.2.1
  have code := Eval.preserve h.choice.path h.entry.text.1 h.entry.text.2
  have ex := h.entry.text.2
  obtain ⟨_, a, start, pos, seg, clear, rsp, txAt, idx, script, ctx, flag, _⟩ :=
    allSetup (f := d.flags) (fs := d.fsBase) code ex top df (readable (by decide))
      (writable (by decide) (by decide))
      (by change (BitVec.truncate 32 _).zeroExtend 64 = _; rw [kind]; rfl)
      (by change (BitVec.truncate 32 _).zeroExtend 64 = _; rw [full]; rfl)
  have pc : d.pc = coreAMD64SignatureHashBase + 171 := by
    have all : Script.Sighash.isSingle (1 : UInt8).toUInt32 = false := by decide
    simp only [h.choice.pc, destination, all, Bool.false_eq_true, false_and, ↓reduceIte]
  rw [← pc] at start
  have path : CheckedTrace permissions d a := start
  obtain ⟨_, ctor, call, dest, fs, mem, stack, body, index, bx, obj, arg, bp⟩ :=
    allCall (f := a.flags) (fs := a.fsBase) (Eval.preserve path code ex) ex rsp ctx flag
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pos] at call
  have run : CheckedTrace permissions d ctor := path.trans call
  rw [clear] at mem
  exact ⟨ctor, run, dest, stack, ⟨arg, obj⟩, bp, ⟨bx.trans script, index.trans idx,
    body.trans txAt⟩, ⟨fs.trans (seg.trans tls), run.direction.trans df⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
