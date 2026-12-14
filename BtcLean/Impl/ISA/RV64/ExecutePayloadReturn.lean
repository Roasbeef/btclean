import BtcLean.Impl.ISA.RV64.ExecutePayloadObserve
import BtcLean.Impl.ISA.RV64.ExecutePositiveReturn
import BtcLean.Impl.ISA.RV64.ExecuteFalseReturn

/-!
  # Public RV64 Execute return for one pushed slice

  The true branch returns nil. Only the false branch calls convT
  again to copy ErrEvalFalse. Both paths retire the public return
  after consuming the stack item.

  Checked claims:
  * The checked Execute return restores the caller's stack and
    goroutine and returns nil exactly for a true payload.
  * A false payload returns the linked Go error type and copied
    error object with the main stack at depth zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

/-- The alternate stack drop receives a typed response. A second
conversion is required only at a reached false pop with intact
caller links and protected inputs. -/
def PayloadCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm main ra g : Word) (start : State) : Prop :=
  ∃ during, DropLive live during old vm main ∧ Runtime p respond during start ∧
    ∀ prior t, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t →
      SavedCalls prior (base old) vm ra → Preserved live old 296 m prior →
      PoppedFalse prior (base old) vm g t →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive t

/-- The last checked instruction returns Execute's error interface.
The false branch makes exactly one further error conversion. -/
def PayloadReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm ra g : Word) (start : State) (verdict : Bool) : Prop :=
  ∃ during before t, (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    if verdict then
      ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start before ∧
      Accepted live m old vm ra g verdict t
    else
      ∃ finalLive, ViaErrors p during finalLive respond start before ∧
        Rejected live m old vm ra g verdict t

/-- Execute on a single pushed payload returns nil for a true
Script Boolean and ErrEvalFalse for a false Script Boolean. -/
theorem FirstPush.finish
    (req : FirstPush p live m old vm main ra (r 27) (r 10) pk (r 12).toNat token [] s t)
    (success : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra &&& ~~~1 = ra)
    (calls : PayloadCalls p live respond m old vm main ra (r 27) (invoke s ra))
    (nonempty : 0 < pk.length) (bound : pk.length ≤ 10000)
    (parsed : Script.Token.read pk[0] (pk.drop 1) = some (token, []))
    (positive : 0 < token.data.length) :
    PayloadReturn p live respond m old vm ra (r 27) (invoke s ra)
      (Script.castToBool token.data) := by
  obtain ⟨during, regions, runtime, reject⟩ := calls
  obtain ⟨prior, v, via, saved, popped⟩ :=
    req.observed success env images image ctx clear item free frame drop checks regions runtime
      nonempty bound parsed positive
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  obtain ⟨links, _, _, _, kept⟩ := saved
  unfold PoppedPayload at popped
  cases value : Script.castToBool token.data with
  | true =>
    rw [value, ite_eq_left rfl] at popped
    have yes : PoppedTrue prior (base old) vm (r 27) v := popped
    obtain ⟨before, u, tail, decoded, last, accepted⟩ :=
      yes.finishSaved links kept (returnedFrame success).engine clear free images checks
        read align link
    exact ⟨during, before, u, decoded, last, via.append tail, accepted⟩
  | false =>
    rw [value, ite_eq_right (by decide)] at popped
    have no : PoppedFalse prior (base old) vm (r 27) v := popped
    obtain ⟨finalLive, protect, response⟩ := reject prior v via links kept no
    obtain ⟨u, box, result⟩ :=
      no.boxSaved links kept success env checks drop (frameAccess image ctx)
        free clear protect response
    obtain ⟨before, w, tail, decoded, last, rejected⟩ :=
      result.finish images drop checks read align link
    exact ⟨during, before, w, decoded, last, finalLive, ⟨v, via, box.append tail⟩, rejected⟩

end BtcLean.Impl.ISA.RV64.Execute
