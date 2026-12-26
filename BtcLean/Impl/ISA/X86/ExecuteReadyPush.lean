import BtcLean.Impl.ISA.X86.ExecutePassed
import BtcLean.Impl.ISA.X86.ExecuteSince
import BtcLean.Impl.ISA.X86.ExecuteSteppedNext
import BtcLean.Impl.ISA.X86.ExecuteSteppedPush
import BtcLean.Impl.ISA.X86.ExecuteWorldMoves

/-!
  # A data push beside the Go heap on x86-64

  Checked claims:
  * A push of up to 520 bytes leads to Step's test of the outcome.
  * From there, the loop calls Step at the next opcode.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept field_apart)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {k : Site} {c : Cursor}
  {m heap : Memory} {old g data cap : Word} {t : State} {bytes rest : List UInt8}
  {token : Script.Token}

/-- The selected script after some steps. -/
theorem script_after (h : ParseInput p (Around I old) m old g data cap bytes)
    (kept : Preserved (Around I old) old 296 m heap) :
    ParseInput p (Around I old) heap old g data cap bytes := by
  have := script_rebase (J := fun _ => False) h kept
  simpa only [or_false] using this

/-- The script with the records of the runtime among the unchanged bytes. -/
theorem script_wide (h : ParseInput p (Around I old) m old g data cap bytes) :
    ParseInput p (Wide H I old) m old g data cap bytes :=
  script_rebase h fun _ _ _ _ => rfl

/-- Fewer bytes are unchanged. -/
theorem kept_wide (h : Preserved (Wide H I old) old 296 m heap) :
    Preserved (Around I old) old 296 m heap :=
  fun a n span away => h a n (span.mono fun _ => .inl) away

/-- A data push. -/
theorem Ready.push (h : Ready p H I k c t) (room : c.items < 1003)
    (bound : c.bytes.length ≤ 10000)
    (read : Script.Token.read (c.bytes[c.pos]'h.step.remaining.1) (c.bytes.drop (c.pos + 1)) =
      some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p t fun u =>
      Passed p H I k { c with pos := c.pos + token.byteSize, items := c.items + 1 } u ∧
      Since p H I k 0 c.items t.mem u.mem ∧
      PushItem p u.mem k.main c.data c.bytes.length c.pos c.cap.toNat c.items token := by
  refine arrives_mono (h.step.pushed (h.world.wide h.script) (script_wide h.script) room bound read
    push limit) fun u ⟨after, engine, item, slots⟩ => ?_
  obtain ⟨frame, grown, world⟩ := h.world.stepped after.kept h.script
  exact ⟨⟨world, script_after h.script (kept_wide after.kept), after.rebase⟩,
    ⟨frame, grown, engine, slots, h.world.cached after.kept⟩, item⟩

/-- The next call of Step changes only the index of the opcode in the engine. -/
theorem repeat_engine {vm ordinal : Word} (apart : DisjointRead (child old) 440 vm 440) :
    EngineKept vm m (repeatCall m (child old) vm ordinal) := by
  intro off n fits gap _ _
  rw [repeatCall]
  exact (((apart.storeField 376 8 (by decide)).field off n fits).read_store _ _).trans
    ((field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _)

/-- The loop calls Step at the next opcode. -/
theorem Passed.next (h : Passed p H I k c t) (some' : 0 < c.items) (few : c.items ≤ 1000)
    (bound : c.bytes.length ≤ 10000) (more : c.pos < c.bytes.length)
    (valid : Spend.Parses (c.bytes.drop c.pos)) :
    CheckedArrives p t fun u =>
      Ready p H I k { c with ordinal := c.ordinal + 1 } u ∧
      Since p H I k 0 c.items t.mem u.mem := by
  have env := h.world.wide h.script
  have ctx := script_wide (H := H) h.script
  obtain ⟨d, same⟩ : ∃ d, c.items = d + 1 := ⟨c.items - 1, by omega⟩
  have at_ := h.step
  rw [same] at at_
  refine arrives_mono (at_.next env ctx bound more valid (by omega)) fun u ⟨mem, ready⟩ => ?_
  obtain ⟨frame, grown, world⟩ := h.world.stepped ready.kept h.script
  rw [← same] at ready
  have gap := (env.access ctx).apart
  have space := env.space ctx (d := 0) (by decide)
  refine ⟨⟨world, script_after h.script (kept_wide ready.kept), ready.rebase⟩, frame, grown, ?_,
    fun off n fits => ?_, h.world.cached ready.kept⟩
  · rw [mem]
    exact repeat_engine gap
  rw [mem, repeatCall]
  exact (((space.frame.flip.storeField 376 8 (by decide)).field off n (by omega)).read_store
    _ _).trans (((space.away.flip.storeField 160 8 (by decide)).field off n (by omega)).read_store
    _ _)

end BtcLean.Impl.ISA.X86.Execute
