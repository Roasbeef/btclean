import BtcLean.Impl.ISA.X86.MultisigFailed
import BtcLean.Impl.ISA.X86.MultisigPopped
import BtcLean.Impl.ISA.X86.MultisigTakeSigs

/-!
  # The extra item in btcd's opcodeCheckMultiSig on x86-64

  After the last signature the opcode pops one more item. NULLDUMMY requires
  this item to be empty.

  Checked claims:
  * The opcode goes on exactly if NULLDUMMY admits the item. Otherwise it
    returns a script error.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {sp g vm link keys sigs value : Word} {depth : Nat} {c : Call} {cur : Cursor}
  {index n k len cost fee hashFee checkFee : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {s : State} {w : Nat → Word} {recs : List Word}

/-- The words of the frame after the second loop. -/
abbrev dummyWords (vm link keys sigs : Word) (n k : Nat) : Segwit.Fields :=
  [(112, 8, word k), (280, 8, sigs), (208, 8, word k), (168, 8, word n), (320, 8, keys),
    (216, 8, word n), (336, 8, vm + 288), (632, 8, vm), (592, 8, link)]

/-- After the last signature the opcode asks for the extra item. -/
theorem askDummy (h : Kept p H layout sp g depth I start first
      ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1330) sp g s) (regs : FilingRegs sigs n k k s.regs) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        (dummyWords vm link keys sigs n k ++ buffers w) cost m ∧
      Enters btcdAMD64NipNBase (here + 1691) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨r0, r8, r6, r3, r1, r2⟩ := regs
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code h text 280 8 sigs rfl
  go_step text run [r8]
  go_put user code h text 112 8 (word k) rfl
  go_step text run [r6, r3]
  rw [ite_eq_left (by simp)]
  go_step text run [known% h 336 8 (vm + 288)]
  exact ⟨h.get user 336 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- Bit 1 of the flag word is NULLDUMMY. -/
theorem flagWord_dummy (flags : Script.Flags) :
    (Spend.flagWord flags).getLsbD 1 = flags.nullDummy := by
  cases flags
  decide +revert +kernel

/-- The word compares as its number. -/
theorem word_zero (small : n < 2 ^ 63) : (word n == 0) = decide (n = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg BitVec.toNat same
  rwa [word_nat (by omega)] at this

/-- NULLDUMMY admits the extra item. -/
theorem passDummy (h : Kept p H layout sp g depth I start first
      (dummyWords vm link keys sigs n k) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 1691) sp g s) (t3 : s.regs 3 = word len) (t7 : s.regs 7 = 0)
    (flagsAt : UserSpan p.readable vm 4 ∧ readLE s.mem vm 4 = Spend.flagWord flags)
    (fine : flags.nullDummy = false ∨ len = 0) :
    CheckedArrives p s fun u => (Runs (here + 1804) sp g u ∧ u.regs 0 = vm) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t7]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 632 8 vm, flagsAt.2]
  refine ⟨h.get user 632 8 (by decide), flagsAt.1, ?_⟩
  rw [Spend.flagWord_loaded, flagWord_dummy]
  rcases fine with off | none
  · rw [off, ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩
  cases flags.nullDummy
  · rw [ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩
  rw [ite_eq_right (by decide)]
  go_step text run [t3, none]
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- NULLDUMMY refuses the extra item, and the opcode builds an error. -/
theorem blameDummy (h : Kept p H layout sp g depth I start first
      (dummyWords vm link keys sigs n k) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1691) sp g s) (t3 : s.regs 3 = word len)
    (t7 : s.regs 7 = 0)
    (flagsAt : UserSpan p.readable vm 4 ∧ readLE s.mem vm 4 = Spend.flagWord flags)
    (on : flags.nullDummy = true) (some' : len ≠ 0) (small : len < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        [(576, 8, 43), (568, 8, here + 3415318#64), (560, 8, 49), (592, 8, link)] cost m ∧
      Enters btcdAMD64ConvTBase (here + 1785) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 560 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t7]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 632 8 vm, flagsAt.2]
  refine ⟨h.get user 632 8 (by decide), flagsAt.1, ?_⟩
  rw [Spend.flagWord_loaded, flagWord_dummy, on, ite_eq_right (by decide)]
  go_step text run [t3]
  rw [ite_eq_right (by rw [word_zero small]; simpa using some')]
  go_step text run []
  go_put user code h text 560 8 49 rfl
  go_step text run []
  go_put user code h text 568 8 (here + 3415318#64) rfl
  go_step text run []
  go_put user code h text 576 8 43 rfl
  go_step text run []
  go_forget h [(576, 8, 43), (568, 8, here + 3415318#64), (560, 8, 49), (592, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The opcode returns the error. -/
theorem leaveDummy (h : Kept p H layout sp g depth I start first
      [(576, 8, 43), (568, 8, here + 3415318#64), (560, 8, 49), (592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 1785) sp g s) :
    CheckedArrives p s fun u => (Runs link (sp + word 600) g u ∧ u.regs 0 ≠ 0) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 592 8 link]
  have held : readLE s.mem (sp + 592#64) 8 = link := h.holds (592, 8, link) (by simp)
  rw [held]
  exact ⟨h.get user 584 8 (by decide), h.get user 592 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- The flags are still in the engine. -/
theorem Env.flags_now {m : Memory} {a : StackArea} (env : Env p I c cur index flags script start)
    (user : Canonical p) (f : GoFrame p H a c.thread I start m) :
    UserSpan p.readable c.vm 4 ∧ readLE m c.vm 4 = Spend.flagWord flags := by
  have word := env.load user f (off := 0) (k := 4) (by decide)
  rw [show c.vm + BitVec.ofNat 64 0 = c.vm from BitVec.add_zero _] at word
  exact ⟨word.1, word.2.trans env.flags⟩

/-- From the end of the second loop to the script code. -/
theorem Filing.next (at_ : Filing p H I sp depth c flags start first keys sigs cost recs s)
    (all : recs.length = c.sigs.length) (env : Env p I c cur index flags script start)
    (needs : Needs p lib H depth fee hashFee checkFee I start) (canonical : c.back.toNat < 2 ^ 47)
    (room : cost + c.sigs.length * H.charge 32 + H.charge 24 ≤ H.room first) :
    Served p lib (fun t => if flags.nullDummy && !c.dummy.bytes.isEmpty then
        Failed p H I sp depth c start first (cost + c.sigs.length * H.charge 32 + H.charge 24) t
      else Popped p H I sp depth c flags start first keys sigs
        (cost + c.sigs.length * H.charge 32) recs t) s := by
  obtain ⟨run, regs, paused, tables, -, young⟩ := at_
  rw [all] at regs paused
  have user := needs.user
  have code := needs.code
  -- The loop is over.
  refine .block (askDummy paused.begin code user needs.deep run regs)
    fun t ⟨m, k, enters, t0, t3⟩ => ?_
  have ⟨h, e⟩ := paused.finish k
  have tables := tables_far tables paused.lower e far_frame
  rw [show c.below + (1 + (c.sigs.length - c.sigs.length)) = c.below + 0 + 1 by omega] at h
  -- nipN returns the extra item.
  refine .block (h.nip env needs enters (of_decide_eq_true rfl) t0 t3 c.item_dummy
    (of_decide_eq_true rfl)) fun u ⟨⟨run, _, u3, _, u7⟩, h, e⟩ => ?_
  have tables := tables_far tables ‹Paused p H I sp depth c start first _ _ _ _ m›.lower e
    (far_pop (by decide))
  have flagsAt := env.flags_now user h.frame
  have small := (env.items c.dummy (.head _)).2.2.1
  by_cases bad : (flags.nullDummy && !c.dummy.bytes.isEmpty) = true
  · obtain ⟨on, some'⟩ := Bool.and_eq_true_iff.mp bad
    have used := h.grown.room
    obtain ⟨d, fits, checks⟩ := needs.checks
    refine .block (blameDummy h.stage.kept code user needs.deep run u3 u7 flagsAt on
      (by simpa using some') (by omega)) fun v ⟨m, k, enters, v0, v3⟩ => ?_
    have error : ErrorAt m (sp + word 560) 49 (here + 3415318#64) 43 := by
      refine ⟨k.holds (560, 8, 49) (by simp), ?_, ?_⟩
      · exact field_at sp 560 8 ▸ k.holds (568, 8, here + 3415318#64) (by simp)
      exact field_at sp 560 16 ▸ k.holds (576, 8, 43) (by simp)
    refine k.box checks.boxes enters checks.convert (by omega) (of_decide_eq_true rfl) checks.type
      v0 v3 (by decide) (by decide) error (by omega) (of_decide_eq_true rfl) (by decide)
      fun w run k _ => ?_
    refine .block (leaveDummy k code user canonical run) fun x ⟨⟨run, nonzero⟩, same⟩ =>
      .done ?_
    rw [ite_eq_left bad]
    refine ⟨run, nonzero, same ▸ ?_⟩
    exact ((h.stage.turn k).forget (fun _ no => by cases no)).weaken (by omega)
  refine .block (passDummy h.stage.kept code user run u3 u7 flagsAt ?_)
    fun v ⟨⟨run, v0⟩, same⟩ => .done ?_
  · cases on : flags.nullDummy with
    | false => exact .inl rfl
    | true =>
      right
      simpa [on] using bad
  rw [ite_eq_right bad]
  exact ⟨run, v0, same ▸ h, same ▸ tables, young⟩

end BtcLean.Impl.ISA.X86.Multisig
