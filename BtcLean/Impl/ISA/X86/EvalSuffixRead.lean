import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRead

/-!
  # The failed reader after an occupied stack

  The reader enters with its previous allocation. An incomplete token
  has no data to copy. GetOp clears the temporary vector's occupied
  length while retaining its capacity and preserving the main stack.

  Checked claims:
  * A failed read returns through a checked RET to EvalScript+533.
  * The invalid opcode and precise failed cursor accompany a zero
    result, unchanged stack and empty temporary vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory}
  {r : Nat → Word} {base sp low fs err canary ret data stop : Word}
  {op : UInt8} {tail program : List UInt8} {h : Mark}

/-- The reached position advances once. The checked CALL and RET run
the failing reader on the actual suffix, leaving both capacity and
all previously inserted payloads available to their owners. -/
theorem Current.failedRead
    (state : Current p live r m base low sp fs err ret stop h)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (env : Inputs p live m r base sp low fs err canary data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (remaining : Suffix data program h.cursor (op :: tail))
    (pending : h.rest = op :: tail) (bad : Script.Token.read op tail = none) :
    ∃ call t, Invoke p base sp fs stop h call ∧ Returns p call (· = t) ∧
      Point p live r m low sp fs err ret stop h.array h.count h.items h.buf h.cap
        (base + 533) (h.cursor + word (failedAdvance (op :: tail))) h.items.length [] t ∧
      t.regs 0 = 0 ∧ readLE t.mem (sp + 180#64) 4 = 0xff := by
  obtain ⟨_, view, _⟩ := remaining.ready state.1.frame prog env object
  obtain ⟨loop, advance, point, _⟩ := state.1.advance env prog state.2 view.live
  rw [Nat.sub_add_cancel state.1.storage.depth] at point
  obtain ⟨endAt, script, nextEnv, reader, safe⟩ := remaining.ready point.frame prog env object
  obtain ⟨_, call, path, args⟩ := point.invoke prog
    (point.frame.mapped prog.ready.text prog.ready.exec env.reserved.image) endAt script reader
  have invoke : Invoke p base sp fs stop h call :=
    ⟨loop, advance, point.site, path, by rw [pending]; exact args⟩
  have empty : Output.payload (op :: tail) = [] := by rw [Output.payload, Scan.read, bad]
  obtain ⟨last, t, route, dec, step, addr, tls, restored, keep, read, vec⟩ :=
    SecondCall.read (response := fun _ => none) args path
      (nextEnv.extend (fun _ h => .inl (.inl h))) reader prog.access prog.write safe
      prog.caller.2.1 (prog.ready.exec.2 533 (by decide +kernel)).1 point.storage.reader
      (by rw [empty]; intro larger; exact False.elim (Nat.not_lt_zero _ larger))
  obtain ⟨⟨_, child, it, _, dst, vector, _, _, rbp, obj⟩, area, _, link, _, _, push⟩ := args
  rw [area, vector] at keep
  rw [it, dst, ReadResult, Scan.read, bad] at read
  rw [empty, List.length_nil, ite_eq_left (Nat.zero_le _), vector] at vec
  rw [GetOp.VectorPath, empty, List.length_nil, ite_eq_left (Nat.zero_le _)] at route
  have reads := readKeeps env.copy.depth push point.storage.reader keep
  have kept : Kept live low sp loop.mem t.mem :=
    fun _ _ span gap => reads _ _ (span.mono fun _ x => .inl (.inl x))
      (gap.storeField 16 120 (by decide))
  have same := kept.slot env.reserved env.copy.depth
  have key := env.copy.key
  have main := env.copy.output
  have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  refine ⟨call, t, invoke, ⟨last, t, route, dec, step, rfl⟩,
    ⟨addr.trans link, tls, ?_, ?_, ?_, ?_, vec, read.2.2, ?_, ?_⟩, read.1, read.2.1⟩
  · obtain ⟨top, _, frame, script, _⟩ := restored
    exact ⟨by rw [top, child, BitVec.sub_add_cancel], frame.trans (rbp.trans point.regs.2.1),
      script.trans (obj.trans point.regs.2.2)⟩
  · apply point.frame.after (fun _ _ fits _ => same _ _ fits)
      (kept.external key.1 key.2.2.2.1 prog.caller.2.1)
      (fun _ _ span => kept.external span.1 span.2.1)
    intro a code image exec _
    exact preserve (path.trans (route.tail step)) image exec
  · exact point.storage.after point.storage.reader fun _ _ span gap =>
      reads.external span (gap _ _ env.copy.frame) (gap _ _ parent)
  · exact point.head.after fun i hi =>
      kept.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) (outside.field i 8 hi)
  · rw [same _ _ (by decide) (by decide) (by decide), point.position]
  rw [same _ _ (by decide) (by decide) (by decide), point.active]

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
