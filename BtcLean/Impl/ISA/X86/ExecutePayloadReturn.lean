import BtcLean.Impl.ISA.X86.ExecutePushObserve
import BtcLean.Impl.ISA.X86.ExecutePositiveReturn

/-!
  # The checked x86-64 btcd return for a payload

  Both outcomes box the ignored alternate-stack drop error. A false
  Boolean alone requires a second conversion at CheckErrorCondition.
  Each external response is tied to its reached call.

  Checked claims:
  * A true payload returns a nil error to Execute's caller.
  * A false payload returns ErrEvalFalse, including for negative zero.
  * Both paths return via the public wrapper's checked RET.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}


variable {bp : Word}

/-- The alternate-stack drop receives a response. The second error
conversion is required only if the linked Boolean pop returns false. -/
def PayloadCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm main bp ra g : Word) (start : State) : Prop :=
  ∃ during, DropLive live during old vm main ∧ Runtime p respond during start ∧
    ∀ t, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start t →
      Observed live m old fs vm bp ra g 0 t →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive t

/-- The checked public return conveys the Script verdict. Only the
false branch boxes and returns the second error. -/
def PayloadReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm bp ra g : Word) (start : State) (verdict : Bool) : Prop :=
  ∃ during before t,
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    if verdict then
      ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start before ∧
      Accepted live m old fs vm bp ra g verdict t
    else
      ∃ finalLive, ViaErrors p during finalLive respond start before ∧
        Rejected live m old fs vm bp ra g verdict t

/-- The only push on the locking script reaches the public Execute
return with a nil error precisely when the payload casts to true. -/
theorem FirstPush.finish
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) (r 0)
      bytes (r 1).toNat token [] s u)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47)
    (calls : PayloadCalls p live respond m old fs vm main (r 5) ra (r 14) (invoke s ra))
    (bound : bytes.length ≤ 10000) (pos : 0 < token.data.length)
    (limit : token.data.length ≤ 520) :
    PayloadReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra)
      (Script.castToBool token.data) := by
  obtain ⟨during, regions, runtime, reject⟩ := calls
  obtain ⟨v, run, obs⟩ :=
    first.observed h env images image ctx free clear item drop checks regions runtime
      bound pos limit
  have read := region ctx.access.layout.read env.read
  cases value : Script.castToBool token.data with
  | true =>
    rw [value, ite_eq_left rfl] at obs
    obtain ⟨before, t, tail, decoded, last, accepted⟩ := obs.finish images checks read link
    exact ⟨during, before, t, decoded, last, run.append tail, accepted⟩
  | false =>
    rw [value, ite_eq_right (by decide)] at obs
    obtain ⟨finalLive, protect, response⟩ := reject v run obs
    obtain ⟨u, box, result⟩ :=
      obs.box checks drop read (region ctx.access.layout.write env.write) free clear
        protect response
    obtain ⟨before, t, tail, decoded, last, rejected⟩ := result.finish images drop checks read link
    exact ⟨during, before, t, decoded, last, finalLive, ⟨v, run, box.append tail⟩, rejected⟩

end BtcLean.Impl.ISA.X86.Execute
