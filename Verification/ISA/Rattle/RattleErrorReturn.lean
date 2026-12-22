import RattleReturnBlock
import RattleSignatureBox

/-!
  # Returning the converted DER error

  Each conversion site has its own continuation. The first three
  contain one extra NOP before RET. The processor returns the same
  interface table and the runtime's pointer at every site.

  Checked claims:
  * Five or six cycles after the service, the checker returns through
    the saved link with the original frame and the exact error pair.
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

variable {ra bp : Word}

/-- The first three sites have a NOP between the restoring POP and RET. -/
def errorExitCycles : DerFailure → Nat
  | .tooShort | .tooLong | .sequenceTag => 6
  | _ => 5

set_option maxHeartbeats 3600000 in
/-- Every decoded error epilogue restores the saved frame, returns
the table and pointer pair and leaves all memory unchanged. -/
theorem signature_error_exit (fault : DerFailure)
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (read : UserSpan p.readable sp 72) (top : r 4 = sp) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m (sp + 40) 8 = bp)
    (address : readLE m (sp + 48) 8 = ra) (user : ra.toNat < 2 ^ 47) :
    ReturnSegment p ⟨btcdAMD64CheckSignatureEncodingBase + derLink fault, r, f, m, fs⟩
      (fun k t =>
        k = errorExitCycles fault ∧ t.pc = ra ∧ t.regs 4 = sp + 56 ∧
        t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
        t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have target : (readLE m (sp + 48) 8).toNat < 2 ^ 47 := by rw [address]; exact user
  cases fault
  all_goals
    simp only [derLink, derOffset, BitVec.reduceAdd]
    rattle_return mapped
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
      Spend.xSlot read (by decide), frame_slot aligned (by decide), target,
      address, rfl, saved⟩

#assert_axioms signature_error_exit

end BtcLean.Impl.ISA.X86.Rattle
