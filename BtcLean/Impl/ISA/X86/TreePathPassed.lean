import BtcLean.Impl.ISA.X86.KeyPathRun
import BtcLean.Impl.ISA.X86.TreePathScan

/-!
  # The state after verifyWitnessProgram for a script path on x86-64

  The function returns to Step with an error, or with nil and a mark in the
  Taproot data. In both cases the caller finds its frame, its inputs and the
  engine unchanged, except for the pointer to the new Taproot data.

  Checked claims:
  * What a stretch of the function leaves alone gives the state that the caller
    needs, as after a key spend.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (KeyPassed Seat touched verifyArea)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop}
  {sp g link vm wit cap o data len room : Word}
  {d n k cost : Nat} {m heap : Memory} {t u : State} {ok : Prop}

/-- The inputs of the function after it has made the Taproot data. -/
abbrev Joined (I : Word → Prop) (vm o x : Word) : Prop := (I x ∨ Inner vm 440 x) ∨ Inner o 72 x

/-- The caller gets the verdict. -/
theorem passedOf (h : WitnessKeyPath.Filled p H sp g d I vm o wit cap link data len room n k m t)
    (own : Seat p H ⟨sp, d, 424⟩ I vm m)
    (rest : GoLocals writerAssert p H ⟨sp, d, 424⟩ g (Joined I vm o) t.mem t.mem verifyArea [] cost
      heap) (ch : Changes [(o, 72)] heap u.mem) (verdict : u.regs 0 = 0 ↔ ok)
    (marked : u.regs 0 = 0 → readLE u.mem (o + 64) 1 = 1) :
    GoEffect p writerAssert H sp (touched vm sp) (H.charge 72 + cost) m u.mem ∧
      KeyPassed p H I m vm o ok u := by
  have held : readLE heap (vm + 424) 8 = o :=
    (rest.frame.read ((inner (off := 424) (size := 8) own.read.1 (by decide)).mono
      fun _ => .inl)).trans h.held
  have late : GoEffect p writerAssert H sp (touched vm sp) cost t.mem heap := by
    refine rest.effect.mono fun r mem => ?_
    simp only [verifyArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 384), by simp, 0, rfl, le_rfl⟩
    exact ⟨_, by simp, .refl _⟩
  have new := h.new.after rest.effect.grown
  have mine : GoEffect p writerAssert H sp [(o, 72)] 0 heap u.mem :=
    new.own (List.mem_singleton_self _) ch
  exact ⟨(h.effect.trans late).absorb h.free (new.own (List.mem_cons_self ..) ch), verdict,
    ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, h.new.apart⟩,
    ⟨h.new.write, h.free, fun i lt => mine.grown.live _ (new.safe.2 i lt).live⟩,
    (ch.read (.single (h.place.2.2.field 424 8 (by decide)))).trans held, marked⟩

end BtcLean.Impl.ISA.X86.WitnessTree
