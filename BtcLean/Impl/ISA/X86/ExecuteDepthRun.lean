import BtcLean.Impl.ISA.X86.ExecuteDepthReturn

/-!
  # Reaching the x86-64 depth error from Execute

  The checked execution reaches the two dispatch checkpoints before
  the single conversion. The post-conversion trace ends with the
  checked RET of the public Execute wrapper.

  Checked claims:
  * A returned engine dispatches all 1,001 complete pushes and
    returns error 16 before testing the top stack item.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script len sigCap main alt bp ra g data index : Word}
  {s t u start : State} {f : Flags} {bytes : List UInt8} {respond : State → Option State}
  {tokens : List Script.Token} {cap : Nat} {capacity : Word}

/-- Execute reaches the last legal depth and then the first
excess depth, boxes one error and reaches its public RET. -/
def DepthReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (cap : Nat) (tokens : List Script.Token) (start : State) (verdict : Bool) : Prop :=
  ∃ excess protect before t,
    ExcessPush p live m old fs vm main bp ra g data index bytes cap tokens start excess ∧
    ViaConversion p protect respond (btcdAMD64EngineStepBase + 1839) 16 0xad0283 38
      excess before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    DepthRejected live m old fs vm main bp ra g index bytes.length verdict t

/-- On a returned engine, 1,001 complete nonempty pushes within
the script length limit lead to the first excess stack depth and
then to the public return of the copied stack-size error. -/
theorem executePushOverLimit
    (ret : Returned p live respond old fs vm pair main alt r f m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity)
    (bound : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes tokens)
    (depth : tokens.length = 1001) (box : DepthImages p live old m) (ra : Word)
    (link : ra.toNat < 2 ^ 47) (regions : RejectLive live protect old vm)
    (runtime : Runtime p respond protect (invoke s ra)) :
    DepthReturn p live respond m old fs vm main (r 5) ra (r 14) data
      (if len = 0 then 1 else 0) bytes capacity.toNat tokens (invoke s ra) false := by
  obtain ⟨t, pushed⟩ := executePushLimit ret env images image ctx code stack free apart
    outside ptr size space bound seq depth ra
  obtain ⟨_, _, _, _, _, _, _, _, prefixRun, _, lastPush, done⟩ := id pushed
  have reached : Runtime p respond protect t :=
    fun _ trace => runtime _ ((prefixRun.trans lastPush).trans trace)
  have read := region ctx.access.layout.read env.read
  have write := region ctx.access.layout.write env.write
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, via, copy⟩ := done.boxDepth depth images read write (returnedFrame success).engine
    free clear box regions reached
  obtain ⟨before, v, run, decoded, last, rejected⟩ := copy.finish images box read link
  exact ⟨t, protect, before, v, pushed, via.append run, decoded, last, rejected⟩

end BtcLean.Impl.ISA.X86.Execute
