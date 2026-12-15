import BtcLean.Impl.ISA.X86.EngineWitnessStripWalk

/-!
  # Reading the signing script after the checked filter

  Checked claims:
  * The signing method's BP and return word survive the complete traversal.
  * The result agrees with removing code separators from the original slice.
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

/-- The signing prologue's saved frame pointer and link to the verifier
survive the checked tokenizer loop and returns. -/
theorem StripReturned.saved (exit : StripReturned ptr code v s)
    (cut : SigningCut u v 107) (entry : LegacyHashAt m body i h bytes method j t u) :
    readLE s.mem (signingSP + 240) 8 = removalSP + 160 ∧
    readLE s.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 := by
  rw [exit.frame _ _ (separate (by decide) (by decide) (by decide)),
    exit.frame _ _ (separate (by decide) (by decide) (by decide)),
    cut.mem, signingSaved, signingSpills, signingStartMem]
  constructor
  · iterate 5 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [readLE_store64, entry.call.caller.2.1]
  iterate 6 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact entry.link

/-- For any separator-free script, the reached call and finite sequence
of token reads return precisely the bytes supplied to the legacy serializer. -/
theorem StripCall.returned (call : StripCall u v k)
    (path : CheckedTrace permissions k s) (fs : s.fsBase = k.fsBase)
    (mem : s.mem = stripMemory k) (push : StripNext s y)
    (ready : StripAt (u.regs 0) code 0 y) (tokens : SeparatorFree code 0) :
    ∃ t, StripWalk (u.regs 0) code 0 y t ∧ StripReturned (u.regs 0) code v t ∧
      ShaReply.argument t.mem (t.regs 0) (t.regs 3) =
        Script.Sighash.removeCodeSeparators code := by
  obtain ⟨t, walk⟩ := ready.walk tokens
  have init : StripFrame k.mem s.mem := mem.symm ▸ stripMemory_frame
  have exit := walk.returned.prepend (call.trace.trans (path.trans push.trace))
    (call.frame.trans (init.trans push.frame))
    (push.caller.2.2.2.1.trans (fs.trans call.caller.2.2.2.1))
  have unchanged := tokens.unchanged
  rw [List.drop_zero] at unchanged
  exact ⟨t, walk, exit, exit.readback.trans unchanged.symm⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
