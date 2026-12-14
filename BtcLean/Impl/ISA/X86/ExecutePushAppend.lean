import BtcLean.Impl.ISA.X86.ExecutePushStage

/-!
  # One more x86-64 data push

  The linked loop leaves Step, calls it again, reads a variable-width
  token and appends its data. Both the intermediate call and the new
  push must retain every existing slice.

  Checked claims:
  * From depth at most 1,000 a nonempty push appends its slice and
    preserves all previous slots, including at the first excess depth.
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

/-- A stack at depth at most 1000 admits one further dispatch.
This includes the first excess item before Step checks its depth. -/
theorem PushStage.appendThrough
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
    (room : tokens.length ≤ 1000)
    (read : Script.Token.read op tail = some (token, rest))
    (positive : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (valid : Spend.Parses rest) :
    CheckedArrives p w (fun out => PushControl vm w.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat (tokens ++ [token]) rest out) := by
  have suffix := stage.suffix
  obtain ⟨items, prior, prev, t, u, rfl, tls, thread, fields, path, _, post⟩ := stage
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  rw [← thread] at access
  have depth : prior.length + 1 ≤ 1000 := by simpa using room
  have space : PushSpace p (child old) vm main data bytes.length prior.length 1003 :=
    { PushSpace.ofReturned h env image ctx outside with room := by omega }
  have full := (Spend.parses_cons op tail).mpr ⟨_, _, read, valid⟩
  obtain ⟨pc, start, run, again, ready, same⟩ :=
    post.done.nextStepWith path access space engine
    free images post.saved post.err post.kept fields depth bound full (by simp)
  rw [thread, tls, ← pushWidth_append, show word prior.length + 1 =
    word (prior ++ [prev]).length by simp [word, BitVec.ofNat_add]] at ready
  rw [show prior.length + 1 = (prior ++ [prev]).length by simp] at ready
  have before := items.keep ctx post.kept ready.kept (by simpa using same)
  rw [List.drop_eq_getElem_cons ready.remaining.1] at suffix
  obtain ⟨rfl, rfl⟩ := List.cons.inj suffix
  obtain ⟨_, _, call, next, _, out, trace, _, last, after⟩ :=
    ready.push h env images image ctx code free clear outside (by omega) bound read
      (Spend.pushBounds read positive) limit
  have retained := before.keep ctx ready.kept after.kept after.done.previous
  have current : PushSpace p (child old) vm main data bytes.length (prior ++ [prev]).length 1003 :=
    { space with room := by omega }
  have control := (after.done.fields next (space.away.storeField _ _ current.fits)
    access.apart ready.context).2
  obtain ⟨_, _, _, _, goroutine, segment, _⟩ := ready.entry
  exact ⟨pc, out, (run.trans next.trace).trans (trace.tail last),
    again.trans control, retained.append after.item, _, token, start, call, rfl, segment, goroutine,
    ready.context, next, trace.tail last, after⟩

/-- A nonempty push advances the checked prefix by one item. It
consumes the next token from the exact byte suffix reached so far.
The flags, P2SH marker and witness field are preserved as well. -/
theorem PushStage.appendWith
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
    (positive : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (valid : Spend.Parses rest) :
    CheckedArrives p w (fun out => PushControl vm w.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat (tokens ++ [token]) rest out) :=
  stage.appendThrough h env images image ctx code free clear outside bound room.le read
    positive limit valid

/-- A nonempty push advances the checked prefix by one item. It
consumes the next token from the exact byte suffix reached so far. -/
theorem PushStage.append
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
    (positive : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (valid : Spend.Parses rest) :
    CheckedArrives p w (PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat (tokens ++ [token]) rest) := by
  obtain ⟨pc, v, run, _, record⟩ :=
    stage.appendWith h env images image ctx code free clear outside bound room read positive limit
      valid
  exact ⟨pc, v, run, record⟩

end BtcLean.Impl.ISA.X86.Execute
