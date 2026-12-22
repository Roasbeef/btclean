import BtcLean.Impl.ISA.X86.ExecuteUnlockAppend
import BtcLean.Impl.ISA.Spend.InitialPushSequence

/-!
  # The write regions for a complete x86-64 push sequence

  Checked claims:
  * The ordinary suffix keeps the initial nil slice in slot zero.
  * Execute preserves all reads outside the frame, stack array,
    opcode position, tokenizer and depth through the last push.
  * The final stage holds every slice in the order it was pushed.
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

/-- The measured script loop preserves its caller and all
unlocking items after the initial nil or nonempty push. -/
theorem executeInitialSequenceFramed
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
    (seq : Spend.InitialPushSequence bytes tokens) (depth : tokens.length ≤ 1000) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun w => PushFrame (child old) vm main s.mem w.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat tokens [] w) := by
  obtain ⟨_, _, _, rfl, read, pos, hi, limit, next⟩ := seq.first nonempty
  obtain ⟨_, _, _, _, first⟩ := firstPushInitial ret env images image ctx code stack free apart
    outside ptr size space nonempty bound ra read
    (pos.imp (fun lo => ⟨lo, hi⟩) fun zero => ⟨zero, HandlerWith.pushEmpty⟩) limit
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨pc, w, begin, frame, _, stage⟩ := first.stageFramed h image ctx code free clear
  obtain ⟨v, suffix, run, _, valid, kept, result⟩ :=
    stage.runKeeping (K := fun out => PushFrame (child old) vm main s.mem out.mem)
      frame (by
        intro _ _ _ _ _ _ before keeps room parsed positive size more
        obtain ⟨addr, _, path, writes, control, ready⟩ :=
          before.appendFramed h env images image ctx code free clear outside bound
            room parsed positive size more
        exact ⟨addr, _, path, control, keeps.trans writes, ready⟩)
      (later := []) (by rw [List.append_nil]; exact next)
      (by simp at depth ⊢; omega)
  obtain rfl := valid.nil_iff.mpr rfl
  exact ⟨pc, v, begin.trans run, kept, result⟩

/-- Execute checks a complete nonempty sequence and reaches its
last dispatch return. The following script's backing header and
unchanged engine fields remain available for a script switch. -/
theorem executePushSequenceFramed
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
    CheckedArrives p (invoke s ra) (fun w => PushFrame (child old) vm main s.mem w.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat tokens [] w) := by
  exact executeInitialSequenceFramed ret env images image ctx code stack free apart outside ptr
    size space nonempty bound (.inl seq) depth ra

end BtcLean.Impl.ISA.X86.Execute
