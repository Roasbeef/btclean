import BtcLean.Impl.ISA.X86.RecordLoops
import BtcLean.Impl.ISA.X86.SigAddRules
import BtcLean.Impl.ISA.X86.TapscriptDispatch

/-!
  # btcd's CHECKSIGADD opcode builds a tapscript verifier on x86-64

  The opcode clears a record and calls newBaseTapscriptSigVerifier, which writes
  its result to the opcode's frame. The opcode then copies this result twice and
  calls the verify method on the last copy.

  Checked claims:
  * The constructor gets the key, the signature and the engine of the opcode.
  * The last copy holds the 36 words of the result.
  * An error of the constructor is the error of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpTapscript (Loaded)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link num e v : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first m0 : Memory} {s : State} {q : SigParse.Args}
  {sig key : List UInt8} {area : List (Nat × Nat)} {r : Nat → Word}

/-- The state of the loop that clears the second record, after `n` rounds. -/
abbrev Wiping (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link num : Word) (sig key : List UInt8)
    (cost : Nat) (r : Nat → Word) : Nat → State → Prop :=
  Filling 1064 addArea p H sp g depth I start first (held q link num sig key) cost 10 11 r 696
    (sigAdd + 640) (sigAdd + 668)

/-- The opcode starts the loop that clears the second record. -/
theorem prepare (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 626) sp g) (held q link num sig key)
      cost s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length) :
    CheckedArrives p s fun u => (Loaded q sig u.regs ∧ u.regs 2 = word key.length) ∧
      Wiping p H sp g depth I start first q link num sig key cost u.regs 0 u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text 640
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨loaded.slice, loaded.engine⟩, two⟩,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
    fun _ _ _ => rfl, rfl, rfl⟩

/-- One round of the loop. -/
theorem wipe (user : Canonical p) (code : Linked p I start addText) (small : n < 4)
    (h : Wiping p H sp g depth I start first q link num sig key cost r n s) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link num sig key cost r (n + 1)) := by
  interval_cases n
  · fill_round user h code 696 712 728 744
  · fill_round user h code 760 776 792 808
  · fill_round user h code 824 840 856 872
  fill_round user h code 888 904 920 936

/-- The opcode calls the constructor. -/
theorem construct (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : Wiping p H sp g depth I start first q link num sig key cost r 4 s)
    (loaded : Loaded q sig r) (two : r 2 = word key.length) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first (Calls maker (sigAdd + 710) sp g)
        (held q link num sig key) cost u ∧ q.At key sig u.regs := by
  obtain ⟨ready, keep, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  clear_step user seat text code at_ 952
  clear_step user seat text code at_ 968
  rename_i m _
  have k1 : readLE m (sp + 392) 8 = q.key := seat.holds (392, 8, q.key) (by simp)
  have k2 : readLE m (sp + 368) 8 = q.keyCap := seat.holds (368, 8, q.keyCap) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, k1, k2]
  exact ⟨ready.get user (q := 392) (by decide), ready.get user (q := 368) (by decide),
    below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), rfl, (keep 2 (by decide) (by decide)).trans two,
    rfl, (keep 0 (by decide) (by decide)).trans loaded.slice.1,
    (keep 3 (by decide) (by decide)).trans loaded.slice.2.1,
    (keep 1 (by decide) (by decide)).trans loaded.slice.2.2,
    (keep 9 (by decide) (by decide)).trans loaded.engine⟩

/-- The parts of the frame that hold the two copies. -/
def copies : List (Nat × Nat) := [(400, 288), (696, 288)]

/-- The loop of the first copy, after `n` rounds. The constructor returned the
error `e`, `v`. -/
abbrev First (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link num e v : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1064 copies p H sp g depth I start first (kept q link num) e v 0 696 m0 (sigAdd + 727)
    (sigAdd + 778)

/-- The loop of the second copy, after `n` rounds. -/
abbrev Second (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link num e v : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1064 copies p H sp g depth I start first (kept q link num) e v 696 400 m0 (sigAdd + 818)
    (sigAdd + 869)

/-- After the constructor the opcode starts the first copy of its result. -/
theorem copyStart (code : Linked p I start addText)
    (h : ReadyIn 1064 area p H sp g depth I start first (Runs (sigAdd + 710) sp g)
      (kept q link num) cost s) :
    CheckedArrives p s
      (First p H sp g depth I start s.mem q link num (s.regs 0) (s.regs 3) s.mem 0) := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text 727
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      seat.frame, .refl, seat.holds, seat.inside, seat.cached⟩, .zero, ⟨rfl, rfl⟩,
    (BitVec.add_zero sp).symm, rfl, rfl⟩

/-- One round of the first copy. -/
theorem copyFirst (user : Canonical p) (code : Linked p I start addText) (small : n < 4)
    (h : First p H sp g depth I start first q link num e v m0 n s) :
    CheckedArrives p s
      (First p H sp g depth I start first q link num e v m0 (n + 1)) := by
  interval_cases n
  · move_round user h code 0 1 2 3
  · move_round user h code 4 5 6 7
  · move_round user h code 8 9 10 11
  move_round user h code 12 13 14 15

/-- One round of the second copy. -/
theorem copySecond (user : Canonical p) (code : Linked p I start addText) (small : n < 4)
    (h : Second p H sp g depth I start first q link num e v m0 n s) :
    CheckedArrives p s
      (Second p H sp g depth I start first q link num e v m0 (n + 1)) := by
  interval_cases n
  · move_round user h code 0 1 2 3
  · move_round user h code 4 5 6 7
  · move_round user h code 8 9 10 11
  move_round user h code 12 13 14 15

/-- The end of the first copy starts the second one. -/
theorem copyNext (user : Canonical p) (code : Linked p I start addText)
    (h : First p H sp g depth I start first q link num e v m0 4 s) :
    CheckedArrives p s fun u => Copied sp 0 696 m0 u.mem 36 ∧
      Second p H sp g depth I start first q link num e v u.mem 0 u := by
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  move_step user seat moved text code from_ at_ 16
  move_step user seat moved text code from_ at_ 17
  x86_block text 818
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, moved,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, .zero, err, rfl, rfl,
    rfl⟩

/-- After the second copy the opcode looks at the error. -/
theorem copyEnd (user : Canonical p) (code : Linked p I start addText)
    (h : Second p H sp g depth I start first q link num e v m0 4 s) :
    CheckedArrives p s fun u => Copied sp 696 400 m0 u.mem 36 ∧
      ReadyIn 1064 copies p H sp g depth I start first
        (Runs (if e = 0 then sigAdd + 905 else sigAdd + 1037) sp g) (kept q link num) 0 u ∧
      u.regs 0 = e := by
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  move_step user seat moved text code from_ at_ 16
  move_step user seat moved text code from_ at_ 17
  x86_block text
  simp only [err.1]
  by_cases fine : e = 0
  · rw [ite_eq_right (by simpa using fine), ite_eq_left fine]
    exact ⟨by dsimp only; decide, _, .refl, moved,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, err.1⟩
  rw [ite_eq_left (by simpa using fine), ite_eq_right fine]
  exact ⟨by dsimp only; decide, _, .refl, moved,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, err.1⟩

/-- The error of the constructor leaves the opcode. -/
theorem giveUp (user : Canonical p) (code : Linked p I start addText)
    (h : ReadyIn 1064 area p H sp g depth I start first (Runs (sigAdd + 1037) sp g)
      (kept q link num) cost s) (error : s.regs 0 ≠ 0) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Fails 1024 sp g link t ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1016) 8 = link := h.locals.holds (1016, 8, link) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, error⟩

/-- The opcode calls the verify method on the last copy. -/
theorem invoke (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : ReadyIn 1064 area p H sp g depth I start first (Runs (sigAdd + 905) sp g)
      (kept q link num) cost s) :
    CheckedArrives p s fun u =>
      ReadyIn 1064 area p H sp g depth I start first (Calls dispatch (sigAdd + 918) sp g)
        (kept q link num) cost u ∧ u.regs 0 = sp + word 400 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl⟩

end BtcLean.Impl.ISA.X86.SigAdd
