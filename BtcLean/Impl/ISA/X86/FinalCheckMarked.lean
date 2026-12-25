import BtcLean.Impl.ISA.X86.FinalCheckCode
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The last check after a spend by the key path of Taproot on x86-64

  After a valid key spend the Taproot data of the engine has a mark.
  CheckErrorCondition of btcd looks at this mark first and returns nil. It does
  not look at the main stack.

  Checked claims:
  * With the mark CheckErrorCondition returns nil, for every main stack.
  * It changes only its own stack area and takes no heap.
-/

namespace BtcLean.Impl.ISA.X86.FinalCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {H : GoHeap} {vm o : Word} {depth : Nat} {I : Word → Prop}
  {start : Memory} {s : State}

/-- With the mark of a valid key spend CheckErrorCondition returns nil. -/
theorem marked_run (enter : GoEnter p H depth 24 here btcdAMD64CheckErrorCondition I start s)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (deep : 48 ≤ depth) (r0 : s.regs 0 = vm) (read : Span p.readable vm 440)
    (object : Span p.readable (o + 64) 1 ∧ o ≠ 0)
    (known : ∀ heap, GoSpent H (s.regs 4) [(s.regs 4 + word 8, 16)] 0 s.mem heap →
      readLE heap (vm + 424) 8 = o ∧ readLE heap (o + 64) 1 = 1) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = 0 ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] 0 s.mem t.mem := by
  have canonical := enter.canonical
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 48) (rs := []) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  generalize readLE s.mem (s.regs 4) 8 = link at canonical b close
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  suffices CheckedArrives p s fun t => Runs link (sp + word 56) (s.regs 14) t ∧ t.regs 0 = 0 ∧
      Kept p H layout sp (s.regs 14) (depth - 48) I start s.mem [(48, 8, link)] 0 t.mem from
    arrives_mono this fun t ⟨back, zero, k⟩ => by
      have ⟨done, effect⟩ := close (b.turn k) back
      exact ⟨done, zero, effect⟩
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  rename_i m0 k0
  clear k0
  subst r0
  have get (off n : Nat) (le : off + n ≤ 440) := (user.read read).field off n le
  obtain ⟨tap, mark⟩ := known _ (by
    have := Kept.over (a := ⟨s.regs 4, depth, 24⟩) enter.frame (by rw [down]; exact k) (by
      change 48 ≤ depth; omega)
    exact this)
  have back : readLE m0 (sp + 48#64) 8 = link := k.holds (48, 8, link) (by simp)
  refine ⟨get 424 8 (by decide), ?_⟩
  rw [tap, ite_eq_right (by simpa using object.2)]
  go_step text run []
  refine ⟨user.read object.1, ?_⟩
  rw [mark, ite_eq_right (by decide)]
  go_step text run [back]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, k⟩

end BtcLean.Impl.ISA.X86.FinalCheck
