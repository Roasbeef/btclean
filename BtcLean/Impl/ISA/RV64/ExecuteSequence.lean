import BtcLean.Impl.ISA.RV64.ExecuteEngineKept
import BtcLean.Impl.ISA.RV64.ExecutePushLoop
import BtcLean.Impl.ISA.RV64.ExecutePushAgain

/-!
  # The loop runs a sequence of data pushes on RV64

  This starts when the loop calls Step for the first opcode of a script and the
  stack is empty. It assumes nothing about the constructor.

  Checked claims:
  * Every run reaches the point after the last push, with all items on the
    stack.
  * The engine fields outside the tokenizer and the counters are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {old g vm pair main ra data : Word}
  {index capacity : Word} {bytes : List UInt8} {tokens : List Script.Token} {t : State}
  {d pos ordinal count : Nat} {token : Script.Token} {rest : List UInt8}

/-- One push of a script, stated with the premises of the loop only. -/
theorem PushReady.pushKept
    (ready : PushReady live m old vm main ra g data index bytes pos capacity.toNat d ordinal count
      t)
    (valid : ScriptIndex index) (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data capacity bytes)
    (space : d < 1003) (size : bytes.length ≤ 10000) (inside : pos < bytes.length)
    (whole : Spend.Parses (bytes.drop pos))
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    rest = bytes.drop (pos + token.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra g data index bytes (pos + token.byteSize) capacity.toNat
        (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat token w.mem ∧
      PriorSlots main d t.mem w.mem ∧ PushControl vm t.mem w.mem ∧
      EngineKept vm t.mem w.mem ∧ readLE w.mem (base old + 248) 8 = vm + 176) := by
  obtain ⟨tail, parses, w, path, after, item, prior, control, out, effects, pushed⟩ :=
    ready.pushEffects (r := fun _ => g) valid env.held env.setup env.images env.parser ctx env.code
      env.dispatch env.table env.clear env.free env.frame env.array space size inside whole parsed
      lo hi bounded
  have stack := pushStackOfReturn (r := fun _ => g) env.held env.setup ctx env.free env.clear
    env.frame env.array
  obtain ⟨kept, slot⟩ := pushed.engineKept effects (initial := t.mem) (fun _ _ _ _ => rfl)
    (stack.atDepth (i := d) (by omega)) env.clear env.array
  exact ⟨tail, parses, w, path, after, item, prior, control, kept, slot⟩

/-- All pushes of the unlocking script. -/
theorem PushReady.sequence
    (ready : PushReady live m old vm main ra g data index bytes 0 capacity.toNat 0 0 0 t)
    (valid : ScriptIndex index) (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data capacity bytes)
    (size : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes tokens)
    (nonempty : 0 < bytes.length) (count : tokens.length ≤ 1000) :
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra g data index bytes bytes.length capacity.toNat
        tokens.length (tokens.length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat tokens w.mem ∧
      EngineKept vm t.mem w.mem ∧ readLE w.mem (base old + 248) 8 = vm + 176) := by
  obtain ⟨op, suffix, rfl⟩ : ∃ op suffix, bytes = op :: suffix := by
    cases bytes with
    | nil => simp at nonempty
    | cons op suffix => exact ⟨op, suffix, rfl⟩
  obtain ⟨head, rest, more, rfl, parse, pos, bound, tail⟩ := seq.read
  obtain ⟨lo, hi⟩ := Spend.pushBounds parse pos
  obtain ⟨suffixEq, -, w, path, after, item, -, -, kept, slot⟩ :=
    ready.pushKept valid env ctx (by decide) size (by simp) (by simpa using seq.parses)
      (by simpa using parse) lo hi bound
  rw [Nat.zero_add] at suffixEq after
  rw [suffixEq] at tail
  obtain ⟨v, loop, cursor, _, within, tailSeq, done, items, -, final⟩ :=
    after.loopKeeping (prior := [head]) (tokens := more) (more := []) item.singleton
      (by simp) (by simpa using pushFits nonempty (by simpa using parse)) (by simp)
      (by simpa using tail) (by simpa [Nat.add_comm] using Nat.le_succ_of_le count)
      (fun heap => EngineKept vm t.mem heap ∧ readLE heap (base old + 248) 8 = vm + 176)
      ⟨kept, slot⟩ (by
        intro u atByte depth item tail found held enough inside whole read lo hi bounded
        obtain ⟨_, _, path, _, last, _, _, _, _, _, _, stored, step, go, mem, ready⟩ :=
          found.nextStep ctx env.setup env.images env.parser env.held.engine env.clear size inside
            enough
        have same := mem.trans stored
        obtain ⟨remaining, _, x, push, post, slot, prev, ctrl, kept, saved⟩ :=
          ready.pushKept valid env ctx (by omega) size inside whole read lo hi bounded
        have stack := pushStackOfReturn (r := fun _ => g) env.held env.setup ctx env.free env.clear
          env.frame env.array
        have ordinal : EngineKept vm u.mem step.mem := fun off k fits token_ _ _ => by
          rw [same]
          exact (field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _
        refine ⟨remaining, x, ((path.tail last).trans go).trans push, post, slot, ?_, ?_,
          held.1.trans (ordinal.trans kept), saved⟩
        · intro i hi off fits
          refine (prev i hi off fits).trans ?_
          rw [same]
          exact priorSlots_index stack.away (d := depth) (by omega) _ _ i hi off fits
        refine PushControl.trans ?_ ctrl
        rw [same]
        exact PushControl.ordinalStore ..)
  have consumed := congrArg List.length (tailSeq.nil_iff.mpr rfl)
  rw [List.length_drop, List.length_nil] at consumed
  obtain rfl : cursor = (op :: suffix).length := by omega
  exact ⟨v, path.trans loop, by simpa using done, items, final⟩

end BtcLean.Impl.ISA.RV64.Execute
