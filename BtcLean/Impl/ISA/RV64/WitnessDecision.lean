import BtcLean.Impl.ISA.RV64.WitnessInspect

/-!
  # Core RV64 witness detection for represented scripts

  The machine decides the header before allocating space for the
  program. A mismatch finishes the entire call without allocating.
  A match reaches the version store and still needs the copy.

  Checked claims:
  * The linked decision follows the original Script witness parser.
  * Every mismatch returns false with a checked 96-byte frame.
  * Every match presents the correct version at the store.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- On either prevector layout, the helper reaches a false exit
or prepares the correct version store according to the original bytes. -/
theorem decideHeader (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead sp 96 base coreRV64IsWitnessProgram.size)
    (write : Span p.writable sp 96)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 96)
    (cell : DataAccess p.readable (base + 0x6b1054#64) 8)
    (cellGap : DisjointRead sp 96 (base + 0x6b1054#64) 8)
    (ptr : readLE m (base + 0x6b1054#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (access : DataAccess p.readable (r 10) 8)
    (layout : Storage m (r 10) data bytes.length) (view : ScriptRange m data stop bytes)
    (obj : DisjointRead sp 96 (r 10) 32) (script : DisjointRead sp 96 data bytes.length)
    (span : Span p.readable data bytes.length)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t => Saved r m t.mem sp guard ∧
      Decision base sp guard r t.mem ((BtcLean.Script.witnessProgram? bytes).map Prod.fst) t) := by
  have gap : DisjointRead sp 96 (r 10 + 28) 4 := obj.field 28 4 (by decide)
  obtain ⟨⟨pc, rs, out⟩, path, dest, raw, arg, ptr0, ptr1, ptr2, live, saved⟩ :=
    enter mapped safe write aligned stack cell cellGap gap ptr valid apart length ex
  dsimp only at dest raw arg ptr0 ptr1 ptr2 live saved
  have size : rs 14 = Core.Count.sx (readLE out (r 10 + 28) 4) := by
    rw [saved.1 _ _ gap]
    exact raw
  subst pc
  rw [← raw] at path
  have now := saved.1.mapped safe mapped
  have step := checkLength now ex live ⟨ptr0, ptr1, ptr2⟩ arg access
    (layout.after saved.1 obj) view.bound size
  by_cases ok : 4 ≤ bytes.length ∧ bytes.length ≤ 42
  case neg =>
    rw [ite_eq_right ok] at step
    obtain ⟨t, run, miss⟩ := step
    rw [outside ok, Option.map_none]
    refine ⟨t, path.trans run, ?_, ?_⟩
    · rwa [miss.1]
    · rw [miss.1]
      exact miss
  rw [ite_eq_left ok] at step
  obtain ⟨t, run, found⟩ := step
  have repr := view.after (out := out) (fun _ hi => saved.1.byte script hi)
  obtain ⟨u, compare, decision⟩ := inspect now ex repr span ok found
  have same : u.mem = out := by
    unfold Decision at decision
    split at decision
    · exact decision.1
    · exact decision.2.1
  refine ⟨u, path.trans (run.trans compare), ?_, ?_⟩ <;> rwa [same]

/-- If the independent parser finds no witness program, the linked
helper returns zero, restores the saved registers and changes memory
only inside its private 96-byte frame. -/
theorem returns_none (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead sp 96 base coreRV64IsWitnessProgram.size)
    (read : Span p.readable sp 96) (write : Span p.writable sp 96)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 96)
    (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1054#64) 8)
    (cellGap : DisjointRead sp 96 (base + 0x6b1054#64) 8)
    (ptr : readLE m (base + 0x6b1054#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (access : DataAccess p.readable (r 10) 8)
    (layout : Storage m (r 10) data bytes.length) (view : ScriptRange m data stop bytes)
    (obj : DisjointRead sp 96 (r 10) 32) (script : DisjointRead sp 96 data bytes.length)
    (span : Span p.readable data bytes.length)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (absent : BtcLean.Script.witnessProgram? bytes = none) :
    Returns p ⟨base, r, m⟩ (ShortReturn r m sp 96) := by
  obtain ⟨t, path, saved, decision⟩ := decideHeader mapped safe write aligned stack cell cellGap
    ptr valid apart length access layout view obj script span ex
  rw [absent, Option.map_none] at decision
  apply Returns.prepend path
  exact finish (saved.1.mapped safe mapped) ex read aligned stack link valid apart saved decision

end BtcLean.Impl.ISA.RV64.Verify.Witness
