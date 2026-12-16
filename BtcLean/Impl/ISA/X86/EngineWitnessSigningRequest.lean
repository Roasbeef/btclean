import BtcLean.Impl.ISA.X86.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.X86.ExecuteSigningResult
import BtcLean.Impl.ISA.X86.EngineWitnessSingleReply

/-!
  # The allocator entry for the ordinary digest

  Checked claims:
  * The active caller reaches the array allocator through
    the measured +605 link. Both type descriptions and the live
    stack guard survive at the call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)

variable {w : State}

/-- The request observed on the regular path, after the four
transaction-copy allocations and before any digest response. -/
structure SigningRequest (w k : State) : Prop where
  /-- The actual instruction sequence connects these two states. -/
  trace : CheckedTrace permissions w k
  /-- The target is the linked Go allocator. -/
  pc : k.pc = btcdAMD64NewObjectBase
  /-- The thread and caller frame agree with the signing method. -/
  caller : k.regs 4 = signingSP ∧ k.regs 5 = signingSP + 240 ∧ k.regs 14 = 0x6000 ∧
    k.fsBase = w.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The argument describes a 32-byte array. -/
  typ : k.regs 0 = btcdAMD64SingleTypeBase
  /-- The sole store pushes the ordinary continuation. -/
  mem : k.mem = storeLE 8 w.mem signingSP (btcdAMD64CalcSignatureHashBase + 605)
  /-- The runtime and both descriptors are still mapped at the request. -/
  images : SigningImages k.mem
  /-- The current thread retains its stack guard. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000

/-- The pushed link is disjoint from all live bytes outside the stack. -/
theorem signingPush {ra : Word} (push : heap = storeLE 8 m signingSP ra) :
    Core.Heap.Preserved live old 296 m heap := by
  intro a n held gap
  rw [push]
  exact DisjointRead.read_store (outside (by decide) (by decide) held gap) _ _

/-- The common allocation site supplies the installed array type
and the link for the ordinary continuation in the reached stack. -/
theorem SigningReady.request (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (resources : SigningImages a.mem)
    (ready : SigningReady body i method ptr code.length z w) :
    ∃ k, SigningRequest w k := by
  have keep := (start.kept copied.kept).trans ready.frame.kept
  have img := entry.signing.after keep
  obtain ⟨_, k, run, pc, sp, bp, g, fs, lo, hi, typ, mem⟩ :=
    signingResult (f := w.flags) (fs := w.fsBase) img.1 img.2.1
      (writable (by decide) (by decide)) ready.caller.1
  rw [← ready.pc] at run
  obtain ⟨_, stack, thread, _, lower, upper⟩ := ready.caller
  have same := keep.trans (signingPush mem)
  exact ⟨k, run, pc, ⟨sp, bp.trans stack, g.trans thread, fs, lo.trans lower, hi.trans upper⟩,
    typ, mem, resources.after same,
    (same _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans entry.guard⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
