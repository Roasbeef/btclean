import BtcLean.Impl.ISA.RV64.ExecuteSwitchFirst
import BtcLean.Impl.ISA.RV64.ExecuteSwitchReady

/-!
  # Crossing from a single unlocking push to a locking script on RV64

  The first successful payload dispatch reaches Step's stack check.
  At the end of the unlocking script Step calls DropN with zero.
  The call's conversion must preserve the two script headers until
  Step selects the nonempty locking script.

  Checked claims:
  * The original item, saved links and protected caller memory survive.
  * Step receives the locking script at its first byte with fresh counters.
  * The path contains one conversion at the actual DropN link.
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
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- A single unlocking push proceeds to Step on the nonempty locking
script with the first slice intact. The locking script may have any
valid suffix, and its first token is still unread. -/
theorem FirstPush.switch
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token [] s t)
    (h : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (headers : Span protect pair 48)
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, []))
    (length : r 11 = word pk.length) (nz : r 11 ≠ 0) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat 1 0 0 u ∧
      PushItem p live m old main script 0 0 sigCap.toNat token u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 := by
  obtain ⟨w, path, state, item, control, inputs⟩ :=
    req.beforeSwitch h env image first clear free clearPair away frame array nonempty size parsed
  have engine := (returnedFrame h).engine
  have pairArray := (returnedFrame h).array
  have data := state.pushData item.singleton control h clean
  have apart := (pushStackOfReturn (.of h) env first free clear frame array).away
  obtain ⟨v, run, call⟩ := state.drop first env images engine size (by decide)
  obtain ⟨a, via, dropped⟩ := call.run (path.trans run)
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop (frameAccess image second) free regions.original regions.link runtime
  have saved := data.dropped dropped engine regions regions.item clear free apart array (by simp)
  obtain ⟨extra, fields, kept⟩ := inputs.dropped state.fields control dropped regions headers
    clear clearPair (pairArray.apart engine.protectedSpan).flip
  obtain ⟨u, switch, ready, items, after⟩ :=
    extra.resume dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1 saved fields kept
      env images image second clear free engine pairArray apart array (by simp) length nz
  exact ⟨u, via.append switch, ready, items 0 (by simp), after⟩

end BtcLean.Impl.ISA.RV64.Execute
