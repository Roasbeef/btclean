import BtcLean.Impl.ISA.X86.EngineWitnessSigningImages
import BtcLean.Impl.ISA.X86.EngineWitnessSigningSelect
import BtcLean.Impl.ISA.X86.ExecuteSingleReturn

/-!
  # The guarded allocation site for a missing SINGLE output

  Checked claims:
  * The call supplies the actual type, with BP and both return links in their slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The reached allocation includes the complete linked type
and a concrete call from the exceptional branch. -/
structure SingleRequest (v k : State) : Prop where
  /-- Both states belong to one checked trace. -/
  trace : CheckedTrace permissions v k
  /-- The real linked allocator is next. -/
  pc : k.pc = btcdAMD64NewObjectBase
  /-- The thread and frame fields are those of the signing method. -/
  caller : k.regs 4 = signingSP ∧ k.regs 5 = signingSP + 240 ∧ k.regs 14 = 0x6000 ∧
    k.fsBase = v.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The incoming argument is the linked 32-byte array descriptor. -/
  typ : k.regs 0 = btcdAMD64SingleTypeBase
  /-- The CALL saves its own continuation at +87. -/
  mem : k.mem = storeLE 8 v.mem signingSP (btcdAMD64CalcSignatureHashBase + 87)
  /-- The allocator and both complete descriptors remain mapped. -/
  images : SigningImages k.mem

/-- Only the pushed link changes during this call. -/
theorem singleKeep (push : k.mem = storeLE 8 v.mem signingSP
    (btcdAMD64CalcSignatureHashBase + 87)) : Core.Heap.Preserved live old 296 v.mem k.mem := by
  intro a n held gap
  rw [push]
  exact DisjointRead.read_store (outside (by decide) (by decide) held gap) _ _

/-- The exceptional branch passes the installed array descriptor
to newobject and pushes the link below the signing frame. -/
theorem SigningCut.request (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i h bytes method j t u) (code : SigningImages v.mem) :
    ∃ k, SingleRequest v k := by
  have image := entry.code.after cut.kept
  obtain ⟨_, k, path, pc, sp, bp, g, fs, lo, hi, typ, mem⟩ :=
    singleCall (f := v.flags) (fs := v.fsBase) (r := v.regs) image.1 image.2.1
      (writable (by decide) (by decide)) cut.caller.1
  rw [← cut.pc] at path
  obtain ⟨_, stack, thread, _, lower, upper⟩ := cut.caller
  obtain ⟨_, _, gor, low, high⟩ := entry.call.caller
  exact ⟨k, path, pc, ⟨sp, bp.trans stack, g.trans (thread.trans gor), fs,
    lo.trans (lower.trans low), hi.trans (upper.trans high)⟩, typ, mem,
    code.after (singleKeep mem)⟩

/-- The prologue and nested CALL retain the original return link
and save the caller BP at the word immediately below it. -/
theorem SingleRequest.saved (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i h bytes method j t u) :
    readLE k.mem (signingSP + 240) 8 = removalSP + 160 ∧
    readLE k.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 := by
  rw [req.mem, cut.mem, signingSaved, signingSpills, signingStartMem]
  constructor
  · iterate 6 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [readLE_store64, entry.call.caller.2.1]
  iterate 7 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact entry.link

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
