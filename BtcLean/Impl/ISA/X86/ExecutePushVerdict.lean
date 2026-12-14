import BtcLean.Impl.ISA.X86.ExecutePushObserved
import BtcLean.Impl.ISA.X86.ExecutePositiveReturn

/-!
  # The x86-64 btcd verdict for several data pushes

  The DropN conversion protects the engine, caller, last item and
  original script. Once PopBool has consumed the last item, only a
  false result requires the additional conversion for ErrEvalFalse.

  Checked claims:
  * The checked Execute return has a nil error exactly when the
    last payload casts to true. It retains the decremented depth.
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

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- The alternate-stack drop receives a response. The second error
conversion is required only if the linked Boolean pop returns false. -/
def PushSequenceCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm main bp ra g : Word) (start : State) (count : Nat) : Prop :=
  ∃ during, DropLive live during old vm (StackPush.slot main (count - 1)) ∧
    Runtime p respond during start ∧
    ∀ t, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start t →
      ObservedAt live m old fs vm bp ra g 0 (count - 1) t →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive t

/-- The checked public return conveys the Script verdict. Only the
false branch boxes and returns the second error. -/
def PushSequenceReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm bp ra g : Word) (start : State)
    (count : Nat) (verdict : Bool) : Prop :=
  ∃ during before t,
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    if verdict then
      ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start before ∧
      AcceptedAt live m old fs vm bp ra g verdict (count - 1) t
    else
      ∃ finalLive, ViaErrors p during finalLive respond start before ∧
        RejectedAt live m old fs vm bp ra g verdict (count - 1) t

/-- After the last push, the checked public return delivers the
truth of the final item and leaves all but one item counted. -/
theorem PushResult.finish
    (done : PushResult p live m old fs vm main (r 5) ra (r 14) (r 0) 1 bytes (r 1).toNat
      tokens t)
    (path : CheckedTrace p (invoke s ra) t) (control : PushControl vm s.mem t.mem)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m)
    (checks : CheckImages p live old m)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000)
    (link : ra.toNat < 2 ^ 47)
    (calls : PushSequenceCalls p live respond m old fs vm main (r 5) ra (r 14)
      (invoke s ra) tokens.length) :
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra)
      tokens.length (Spend.pushTruth tokens) := by
  obtain ⟨during, regions, runtime, reject⟩ := calls
  obtain ⟨v, run, obs⟩ :=
    done.observed path control h env images image ctx clear free outside drop checks
      regions runtime clean bound depth
  have read := region ctx.access.layout.read env.read
  cases value : Spend.pushTruth tokens with
  | true =>
    rw [value, ite_eq_left rfl] at obs
    obtain ⟨before, endState, tail, decoded, last, accepted⟩ := obs.finish images checks read link
    exact ⟨during, before, endState, decoded, last, run.append tail, accepted⟩
  | false =>
    rw [value, ite_eq_right (by decide)] at obs
    obtain ⟨finalLive, protect, response⟩ := reject v run obs
    obtain ⟨u, box, result⟩ :=
      obs.box checks drop read (region ctx.access.layout.write env.write) free clear
        protect response
    obtain ⟨before, endState, tail, decoded, last, rejected⟩ :=
      result.finish images drop checks read link
    exact ⟨during, before, endState, decoded, last, finalLive, ⟨v, run, box.append tail⟩, rejected⟩

end BtcLean.Impl.ISA.X86.Execute
