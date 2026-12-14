import BtcLean.Impl.ISA.RV64.ExecutePushVerdict

/-!
  # Executing a full RV64 sequence of data pushes.

  The selected locking script is the only nonempty script.
  Stack headers are protected across the DropN conversion.
  The second response is required only if the final check
  observes false after the real pop.

  Checked claims:
  * Execute on the returned engine delivers the independent
    last-payload verdict and leaves one fewer stack item.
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
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- DropN needs one error conversion that retains the occupied
prefix. A reached false result needs a second conversion with
the remaining caller links and engine live. -/
def PushSequenceCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm main ra g : Word) (start : State) (count : Nat) : Prop :=
  ∃ during, DropLive live during old vm main ∧ Span during main (24 * count) ∧
    Runtime p respond during start ∧
    ∀ prior t, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t →
      SavedCalls prior (base old) vm ra → Preserved live old 296 m prior →
      PoppedStack prior (base old) vm g (count - 1) false t →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive t

/-- On a returned engine with an empty scriptSig, Execute runs
a nonempty sequence of up to 1,000 data pushes and returns nil
exactly for a true final payload. CLEANSTACK is off. -/
theorem executePushVerdict
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (size : r 11 = word bytes.length)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (link : ra &&& ~~~1 = ra)
    (calls : PushSequenceCalls p live respond m old vm main ra (r 27)
      (invoke s ra) tokens.length) :
    PushSequenceReturn p live respond m old vm ra (r 27) (invoke s ra)
      tokens.length (Spend.pushTruth tokens) := by
  obtain ⟨during, regions, occupied, runtime, reject⟩ := calls
  obtain ⟨t, trace, state, items, control⟩ :=
    executePushSequenceControl ret env images image ctx code dispatch table stack free apart
      frame array rfl size rfl nonempty bound seq count ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, via, cond⟩ :=
    state.condition trace items control h env images image ctx clear free frame array drop
      regions occupied runtime clean bound count
  obtain ⟨v, scan, result⟩ := cond.observe h env checks image ctx clear free frame array seq
    nonempty count
  have data := cond.2.2.2.2.2.2
  have path := via.append scan
  exact result.finish data.calls data.kept (returnedFrame h).engine env images checks drop
    (frameAccess image ctx) free clear link path (reject u.mem v path data.calls data.kept)

end BtcLean.Impl.ISA.RV64.Execute
