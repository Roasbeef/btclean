import RattleEncodingContinuation
import BtcLean.Impl.ISA.X86.EngineWitnessDerBox

/-!
  # All fifteen malformed-signature constructors through the direct CALL

  The constructor writes the selected txscript.Error and computes
  its descriptor and object pointer. The CALL writes the continuation
  address at the top of the stack before entering the conversion
  helper. No instruction inside the runtime executes here.

  Checked claims:
  * All constructors take seven processor cycles to reach runtime.convT.
  * The exact processor endpoint supplies the linked DerBoxCall record.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.Execute (derOffset)

open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (derLink)
open BtcLean.Impl.ISA.Spend.DerFailure (localError)

variable {fault : DerFailure} {z c : State}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add _

set_option maxHeartbeats 4800000 in
/-- The seven checked instructions store the three fault-specific words,
pass the linked descriptor and object pointer and push the exact link. -/
theorem signature_box (fault : DerFailure)
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (write : UserSpan p.writable sp 48) (aligned : sp.toNat % 8 = 0) (top : r 4 = sp + 8) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + derOffset (some fault), r, f, m, fs⟩
      (fun k t =>
        k = 7 ∧ t.pc = btcdAMD64ConvTBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.regs 0 = errorType btcdAMD64ErrorITab ∧ t.regs 3 = sp + 24 ∧
        t.mem = storeLE 8 (localError m sp fault.message.2.1 fault) sp
          (btcdAMD64CheckSignatureEncodingBase + derLink fault)) := by
  have safe := Execute.missesText write ex
  have first := mapped.afterStore 8 (word fault.code) (safe.storeField 24 8 (by decide))
  have second := first.afterStore 8 fault.message.2.1 (safe.storeField 32 8 (by decide))
  have third := second.afterStore 8 fault.message.2.2 (safe.storeField 40 8 (by decide))
  cases fault
  all_goals
    simp only [derOffset]
    rattle_block mapped
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
    rattle_block first
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
    rattle_block second
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
    rattle_block third
    simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd, BitVec.add_zero]
    refine ⟨?_, aligned, ?_⟩
    · simpa using write.field 0 8 (by decide)
    exact Segment.stop (by dsimp only; decide)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Starting from a reached constructor with the original checker
image, the processor reaches the exact linked conversion request. -/
theorem btcd_error_box
    (entry : EncodingRequest m flags i signature key t u method)
    (error : DerErrorEntry u z fault) :
    Segment permissions z (fun k c => k = 7 ∧ DerBoxCall fault z c) := by
  have image := (entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl).after error.kept
  have run := signature_box (r := z.regs) (f := z.flags) (fs := z.fsBase)
    (sp := derSlot) fault image.1 image.2.1 (writable (by decide) (by decide)) (by decide)
    error.stack.1
  rw [← error.pc] at run
  obtain ⟨user, k, c, trace, steps, count, pc, sp, bp, g, fs, lo, hi, desc, obj, mem⟩ := run
  exact ⟨user, k, c, trace, steps, count, trace, pc, sp, ⟨bp, g, fs, lo, hi⟩, desc, obj, mem⟩

#assert_axioms signature_box
#assert_axioms btcd_error_box

end BtcLean.Impl.ISA.X86.Rattle
