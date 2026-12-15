import BtcLean.Impl.ISA.X86.EngineWitnessStripResult
import BtcLean.Impl.ISA.X86.ExecuteCloneCall

/-!
  # Calling the transaction copier

  Checked claims:
  * The actual saved transaction word reaches shallowCopyTx after
    the separator filter returns its original script slice.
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

variable {code : List UInt8} {pos : Nat}

/-- The transaction copy starts at the checked +148 link on the
nonexceptional signing path. -/
structure CloneCall (t a : State) : Prop where
  /-- The linked call follows the filter RET directly. -/
  trace : CheckedTrace permissions t a
  /-- The selected target is the linked copy helper. -/
  pc : a.pc = btcdAMD64ShallowCopyTxBase
  /-- AX points at the transaction stored in the engine. -/
  arg : a.regs 0 = window 0 + 8
  /-- The signing frame, goroutine and zero vector are intact. -/
  caller : a.regs 4 = signingSP ∧ a.regs 5 = signingSP + 240 ∧ a.regs 14 = 0x6000 ∧
    a.fsBase = t.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- The link and all three spills reflect the reached state. -/
  mem : a.mem = storeLE 8 (cloneSpills t.mem signingSP t.regs) signingSP
    (btcdAMD64CalcSignatureHashBase + 148)

/-- The linked call reads the same transaction supplied at entry
despite the three spills and every intervening tokenizer frame. -/
theorem StripReturned.clone (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 107) (entry : LegacyHashAt m body i h bytes method j s u) :
    ∃ a, CloneCall t a := by
  have image := entry.code.after (cut.kept.trans exit.frame.kept)
  obtain ⟨top, old, gor, l, high⟩ := exit.caller
  obtain ⟨_, a, trace, pc, sp, bp, g, fs, lo, hi, arg, mem⟩ :=
    cloneCall (r := t.regs) (f := t.flags) (fs := t.fsBase) image.1 image.2.1
      (writable (by decide) (by decide)) (readable (by decide)) top
  rw [← exit.pc] at trace
  refine ⟨a, trace, pc, ?_, ⟨sp, bp.trans old, g.trans gor, fs, lo.trans l, hi.trans high⟩, mem⟩
  rw [arg, cloneSpills]
  iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  rw [exit.frame _ _ (separate (by decide) (by decide) (by decide)), cut.mem, signingSaved,
    signingSpills]
  iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact (readLE_store64 ..).trans entry.call.args.2.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
