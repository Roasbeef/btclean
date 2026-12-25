import BtcLean.Impl.ISA.X86.ExecuteKeyUnlockLoop
import BtcLean.Impl.ISA.X86.ExecutePushExtend
import BtcLean.Impl.ISA.Spend.ZeroKeyDispatch

/-!
  # An empty public key on the x86-64 unlocking stack

  Checked claims:
  * Every bounded data push advances the repeated Step call, including OP_0.
  * The caller retains both actual slices after the second empty push.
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

variable {op : UInt8} {tail : List UInt8}

/-- Appending a bounded data push preserves the previous items,
engine control fields and the rest of the caller's frame. -/
theorem PushStage.appendDataFramed
    (stage : PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat tokens (op :: tail) w)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (room : tokens.length < 1000)
    (read : Script.Token.read op tail = some (token, rest))
    (kind : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520)
    (valid : Spend.Parses rest) :
    CheckedArrives p w (fun out => PushFrame (child old) vm main w.mem out.mem ∧
      PushControl vm w.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ [token]) rest out) := by
  have suffix := stage.suffix
  obtain ⟨items, prior, prev, t, u, rfl, tls, thread, fields, path, _, post⟩ := stage
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  rw [← thread] at access
  have depth : prior.length + 1 ≤ 1000 := by simpa using room.le
  have space : PushSpace p (child old) vm main data bytes.length prior.length 1003 :=
    { PushSpace.ofReturned (.of h) env image ctx outside with room := by omega }
  have full := (Spend.parses_cons op tail).mpr ⟨_, _, read, valid⟩
  obtain ⟨pc, start, run, mem, again, ready, same⟩ :=
    post.done.nextStepFramed path access space engine
    free images post.saved post.err post.kept fields depth bound full (by simp)
  rw [thread, tls, ← pushWidth_append, show word prior.length + 1 =
    word (prior ++ [prev]).length by simp [word, BitVec.ofNat_add]] at ready
  rw [show prior.length + 1 = (prior ++ [prev]).length by simp] at ready
  have before := items.keep ctx post.kept ready.kept (by simpa using same)
  obtain ⟨_, out, placed, writes, control, stage⟩ :=
    ready.extendData before suffix h env images image ctx code free clear outside bound
      room.le read kind limit
  have step : PushFrame (child old) vm main w.mem start.mem := by
    rw [mem]
    exact PushFrame.again _ _ _ _ _
  exact ⟨pc, out, run.trans placed, step.trans writes, again.trans control, stage⟩

/-- The two measured dispatches retain the signature below the empty
key and leave no unconsumed script bytes. -/
theorem executeZeroKeyFramed {signature : Script.Token}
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
    (seq : Spend.ZeroKeyPush bytes signature op) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun w => PushFrame (child old) vm main s.mem w.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat [signature, ⟨op, []⟩] [] w) := by
  obtain ⟨tail, read, kind, limit, next, last⟩ := seq.dispatch nonempty
  obtain ⟨_, _, _, _, first⟩ := firstPushInitial ret env images image ctx code stack free apart
    outside ptr size space nonempty bound ra read
    (kind.imp_right fun zero => ⟨zero, HandlerWith.pushEmpty⟩) limit
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨pc, w, begin, frame, _, stage⟩ := first.stageFramed h image ctx code free clear
  obtain ⟨_, v, run, kept, _, done⟩ :=
    stage.appendDataFramed h env images image ctx code free clear outside bound
      (by change 1 < 1000; decide)
      next last (Nat.zero_le _) Spend.parses_nil
  exact ⟨pc, v, begin.trans run, frame.trans kept, done⟩

end BtcLean.Impl.ISA.X86.Execute
