import BtcLean.Impl.ISA.X86.ExecutePushLoop
import BtcLean.Impl.ISA.X86.ExecutePushResult

/-!
  # Checked x86-64 execution through the last data push

  The linked constructor selects the unlocking script when nonempty
  and the locking script otherwise. Each push in that script can use
  any direct or prefixed encoding. The checked trace ends at the last
  return to Step, before the final stack and end-of-script checks.

  Checked claims:
  * After the first data push, the checked loop appends all remaining
    items of a nonempty push sequence within the script and stack limits.
  * From Execute on a returned engine, the selected script produces its
    complete stack of slices with no charged operations.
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

/-- A first checked push on a nonempty sequence extends through
every subsequent push. The final trace retains the full stack,
caller and cursor at the end of the selected script.
The flags, P2SH marker and witness field are preserved as well. -/
theorem FirstPush.sequenceWith
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes (token :: tokens))
    (depth : (token :: tokens).length ≤ 1000) :
    CheckedArrives p (invoke s ra) (fun w => PushControl vm s.mem w.mem ∧
      PushResult p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat (token :: tokens) w) := by
  have next : Spend.PushSequence rest tokens := by
    obtain ⟨_, _, _, path, _⟩ := first
    obtain ⟨_, _, _, _, _, _, _, _, result, _⟩ := path
    obtain ⟨lt, read⟩ := result.parsed
    have full : Spend.PushSequence (bytes[0] :: bytes.drop (0 + 1)) (token :: tokens) := by
      rw [← List.drop_eq_getElem_cons lt, List.drop_zero]
      exact seq
    exact full.tail read
  obtain ⟨pc, w, begin, one, stage⟩ := first.stageWith h image ctx code free clear
  obtain ⟨out, run, all, final⟩ :=
    stage.runWith h env images image ctx code free clear outside bound
    next (by simp at depth ⊢; omega)
  exact ⟨pc, out, begin.trans run, one.trans all,
    final.result seq (PushSpace.ofReturned (.of h) env image ctx outside) (separate clear) depth⟩

/-- A first checked push on a nonempty sequence extends through
every subsequent push. The final trace retains the full stack,
caller and cursor at the end of the selected script. -/
theorem FirstPush.sequence
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes (token :: tokens))
    (depth : (token :: tokens).length ≤ 1000) :
    CheckedArrives p (invoke s ra) (PushResult p live m old fs vm main (r 5) ra (r 14)
      data (if len = 0 then 1 else 0) bytes capacity.toNat (token :: tokens)) := by
  obtain ⟨pc, w, run, _, result⟩ :=
    first.sequenceWith h env images image ctx code free clear outside bound seq depth
  exact ⟨pc, w, run, result⟩

/-- Execute on a returned engine consumes a nonempty selected
script of up to 1000 legal nonempty pushes. Step regains control
with every data slice and the payload of the final token on top.
The flags, P2SH marker and witness field are preserved as well. -/
theorem executePushSequenceWith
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
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (depth : tokens.length ≤ 1000) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun w => PushControl vm s.mem w.mem ∧
      PushResult p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat tokens w) := by
  have full : Spend.PushSequence (bytes[0] :: bytes.drop 1) tokens := by
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero]
    exact seq
  obtain ⟨_, _, _, rfl, read, pos, limit, _⟩ := full.read
  obtain ⟨_, _, _, _, first⟩ := firstPush ret env images image ctx code stack free apart outside
    ptr size space nonempty bound ra read (Spend.pushBounds read pos) limit
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  exact first.sequenceWith h env images image ctx code free clear outside bound seq depth

/-- Execute on a returned engine consumes a nonempty selected
script of up to 1000 legal nonempty pushes. Step regains control
with every data slice and the payload of the final token on top. -/
theorem executePushSequence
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
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (depth : tokens.length ≤ 1000) (ra : Word) :
    CheckedArrives p (invoke s ra) (PushResult p live m old fs vm main (r 5) ra (r 14)
      data (if len = 0 then 1 else 0) bytes capacity.toNat tokens) := by
  obtain ⟨pc, w, run, _, result⟩ := executePushSequenceWith ret env images image ctx code
    stack free apart outside ptr size space nonempty bound seq depth ra
  exact ⟨pc, w, run, result⟩

end BtcLean.Impl.ISA.X86.Execute
