import BtcLean.Impl.ISA.X86.EngineWitnessVerifyReply

/-!
  # The x86-64 EQUALVERIFY mismatch returns

  Checked claims:
  * Both checked returns consume the original links, passing
    the linked error table and converted pointer to dispatch.
  * The caller can read error 21 and its full 21-byte message.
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


variable {u a b c back y : State} {stringScratch boxScratch : Memory}

/-- A failed verification runs the two explicit ABI services
between checked client segments. Both calls can change their
private stack bytes independently. -/
def VerifyMismatch (stringScratch boxScratch : Memory) (u y : State) : Prop :=
  (∃ a b c back, StringReturned stringScratch u a b ∧ ErrorReply boxScratch b c back ∧
    VerifyExit back y btcdAMD64ErrorITabBase (window 5)) ∧
  ErrorAt y.mem (window 5) 21 (window 6) 21 ∧
  stringBytes y.mem (window 6) 21 = VerifyMessage.bytes ∧ VerifyWrites u.mem y.mem

/-- The mismatch epilogue uses the actual converted pointer.
The wrapper returns that same error and the exact message bytes. -/
theorem ErrorReply.reject (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b)
    (saved : VerifySaved u.mem) (code : EqualCode u.mem) :
    ∃ y, VerifyMismatch stringScratch boxScratch u y := by
  obtain ⟨_, _, _, _, pc, top, _, thread, _, lo, hi, ptr, _, _, err, msg, kept⟩ := id copy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, data, clear⟩ := id reply
  have frame := clear.trans kept
  have fields := frame.saved saved
  have image := code.after frame.kept
  have ret := verifyReject (sp := equalFrame + 336) (f := back.flags) (fs := back.fsBase)
    image.verify.1 image.verify.2.1 (readable (by decide)) top fields.1 fields.2.1
  rw [← pc] at ret
  obtain ⟨p, q, before, decode, step, target, rsp, bp, g, fs, l, r, same, tag, obj⟩ := ret
  obtain ⟨y, run⟩ := verifyExit (tag := btcdAMD64ErrorITabBase) (obj := window 5)
    ⟨p, q, before, decode, step, target, rsp, bp, g.trans thread, fs,
      l.trans lo, r.trans hi, same, tag, obj.trans ptr⟩ image fields
  refine ⟨y, ⟨a, b, c, back, reply, copy, run⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  exact ⟨err, msg.trans data, frame⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
