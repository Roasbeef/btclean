import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.PayToHashDrop

/-!
  # The parts of CheckErrorCondition on x86-64

  Checked claims:
  * At the end of a script the method asks for the top item as a Boolean, for
    either value of its argument. The rule for a clean stack is off.
  * For a true item the method returns nil.
  * For a false item it asks for a script error and returns it.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Check

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash.Drop (positive)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64CheckErrorConditionBase

/-- The frame of the method and its argument slots. -/
abbrev layout : Layout := ⟨48, 16⟩

variable {p : Permissions} {H : GoHeap} {sp g link vm : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}

/-- The fields of the engine that the method reads at the end of a script. -/
structure Ended (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (vm : Word)
    (n : Nat) : Prop where
  /-- The engine. -/
  engine : Source p H a m vm 440
  /-- The engine has no Taproot context. -/
  taproot : readLE m (vm + 424) 8 = 0
  /-- The engine has no witness program. -/
  witness : readLE m (vm + 392) 8 = 0
  /-- All scripts so far have ended. -/
  over : (readLE m (vm + 136) 8).toInt ≤ (readLE m (vm + 152) 8).toInt
  /-- The flag for a clean stack is off. -/
  clean : (readLE m vm 4).getLsbD 5 = false
  /-- The stack has items. -/
  count : readLE m (vm + 296) 8 = word (n + 1)
  /-- The stack is small. -/
  small : n + 1 < 2 ^ 31

/-- The fields stay while the method uses its frame. -/
theorem Ended.kept {L : Layout} (h : Ended p H ⟨sp, depth, L.top⟩ first vm n)
    (k : Kept p H L sp g depth I start first l cost m) :
    Ended p H ⟨sp, depth, L.top⟩ m vm n := by
  have load (off n : Nat) (le : off + n ≤ 440) :
      readLE m (vm + BitVec.ofNat 64 off) n = readLE first (vm + BitVec.ofNat 64 off) n :=
    k.load h.engine off n le
  have front := load 0 4 (by decide)
  rw [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero _] at front
  exact {
    engine := ⟨h.engine.1, h.engine.2.1.mono fun _ x => x.grown k.effect.grown, h.engine.2.2⟩
    taproot := (load 424 8 (by decide)).trans h.taproot
    witness := (load 392 8 (by decide)).trans h.witness
    over := by
      have one : readLE m (vm + 136) 8 = readLE first (vm + 136) 8 := load 136 8 (by decide)
      have two : readLE m (vm + 152) 8 = readLE first (vm + 152) 8 := load 152 8 (by decide)
      rw [one, two]
      exact h.over
    clean := by rw [front]; exact h.clean
    count := (load 296 8 (by decide)).trans h.count
    small := h.small }

/-- The bit of a flag that is off. -/
theorem flag_bit {w : Word} (h : w.getLsbD 5 = false) :
    (if ((w.truncate 32).zeroExtend 64).getLsbD 5 = true then (1 : Word) else 0) = 0 := by
  rw [ite_eq_right]
  simpa using h

/-- With no flag and no Taproot context the test sees zero. -/
theorem off (w : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& ~~~255 ||| 0 |||
          (0 &&& ~~~255 ||| 0))))))) == 0) = true := by
  bv_decide

/-- The rules before the count of the items pass. -/
theorem enter (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (run : Runs here (sp + word 48) g s) (r0 : s.regs 0 = vm) {final : Bool}
    (r3 : s.regs 3 = if final then 1 else 0)
    (ended : Ended p H ⟨sp, depth, layout.top⟩ first vm n) :
    CheckedArrives p s fun u => Runs (here + 292) sp g u ∧ u.regs 0 = vm ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  subst r0
  have get (off n : Nat) (le : off + n ≤ 440) := (user.read ended.engine.1).field off n le
  have e := ended.kept k
  refine ⟨get 424 8 (by decide), ?_⟩
  rw [e.taproot, ite_eq_left (by decide)]
  go_step text 292 run [r3]
  refine ⟨get 152 8 (by decide), get 136 8 (by decide), ?_⟩
  rw [ite_eq_right (by have := e.over; simp only [decide_eq_true_eq]; omega)]
  cases final with
  | false =>
    change s.regs 3 = 0 at r3
    go_step text 292 run [r3]
    rw [ite_eq_left (by decide)]
    go_step text 292 run [r3]
    refine ⟨user.read (by simpa using ended.engine.1.field 0 4 (by decide)), ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
      run.high⟩, rfl, k⟩
  | true =>
    change s.regs 3 = 1 at r3
    go_step text 292 run [r3]
    rw [ite_eq_right (by decide)]
    go_step text 292 run [r3]
    refine ⟨get 392 8 (by decide), ?_⟩
    rw [e.witness, ite_eq_left (by decide)]
    go_step text 292 run [r3]
    go_step text 292 run [r3]
    refine ⟨user.read (by simpa using ended.engine.1.field 0 4 (by decide)), ?_⟩
    rw [ite_eq_right (by decide), flag_bit e.clean]
    go_step text 292 run [r3]
    rw [ite_eq_left (off _)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
      run.high⟩, rfl, k⟩

/-- The method asks for the Boolean on the stack. -/
theorem ask (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 292) sp g s) (r0 : s.regs 0 = vm)
    (ended : Ended p H ⟨sp, depth, layout.top⟩ first vm n) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 m ∧
      Enters btcdAMD64PopBoolBase (here + 314) sp g m u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  subst r0
  have e := ended.kept k
  go_step text run [e.count]
  refine ⟨user.read (ended.engine.1.field 296 8 (by decide)), ?_⟩
  rw [show BitVec.truncate 32 (word (n + 1)) = BitVec.ofNat 32 (n + 1) by simp [word],
    ite_eq_right (positive e.small)]
  go_step text run [run.stack]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- For a true item the method returns nil. -/
theorem yes (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 314) sp g s) (r3 : s.regs 3 = 0)
    (r0 : (s.regs 0).truncate 8 = 1#8) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [back]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- For a false item the method asks for a script error. -/
theorem no (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 314) sp g s) (r3 : s.regs 3 = 0)
    (r0 : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(32, 8, 44), (24, 8, here + 3455611#64),
        (16, 8, 10), (48, 8, link)] cost m ∧
      Enters btcdAMD64ConvTBase (here + 381) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 16 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_put user code k text 16 8 (10) rfl
  go_step text run []
  go_put user code k text 24 8 (here + 3455611#64) rfl
  go_step text run []
  go_put user code k text 32 8 (44) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2853056#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The error of the runtime is the answer. -/
theorem fail (h : Kept p H layout sp g depth I start first l cost s.mem) (known : (48, 8, link) ∈ l)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 381) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) known
  refine from_pc run.pc ?_
  go_step text run [back]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.PayToHash.Check
