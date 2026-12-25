import BtcLean.Impl.ISA.X86.OpTapscriptRules
import BtcLean.Impl.ISA.X86.TapscriptDispatch

/-!
  # btcd's CHECKSIG opcode builds a tapscript verifier on x86-64

  The opcode clears a second record and calls newBaseTapscriptSigVerifier, which
  writes its result to the start of the opcode's frame. The opcode then copies
  this result twice. The last copy is the receiver of the verify method.

  Checked claims:
  * The constructor gets the key, the signature and the engine of the opcode.
  * The last copy holds the 36 words of the result.
  * An error of the constructor is the error of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (popped)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link e v : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first m0 : Memory} {s : State} {q : SigParse.Args} {l : Fields}
  {sig key : List UInt8} {r : Nat → Word}

/-- The state of the loop that clears the second record, after `n` rounds. -/
abbrev Wiping (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig key : List UInt8) (cost : Nat)
    (r : Nat → Word) : Nat → State → Prop :=
  Filling 1104 opArea p H sp g depth I start first (held q link sig key) cost 10 11 r 728
    (checkSig + 1146) (checkSig + 1174)

/-- The opcode starts the loop that clears the second record. -/
theorem prepare (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 1132) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length) :
    CheckedArrives p s fun u => (Loaded q sig u.regs ∧ u.regs 2 = word key.length) ∧
      Wiping p H sp g depth I start first q link sig key cost u.regs 0 u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text 1146
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨loaded.slice, loaded.engine⟩, two⟩,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
    fun _ _ _ => rfl, rfl, rfl⟩

/-- One round of the loop. -/
theorem wipe (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    (h : Wiping p H sp g depth I start first q link sig key cost r n s) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link sig key cost r (n + 1)) := by
  interval_cases n
  · fill_round user h code 728 744 760 776
  · fill_round user h code 792 808 824 840
  · fill_round user h code 856 872 888 904
  fill_round user h code 920 936 952 968

/-- The opcode calls the constructor. -/
theorem construct (user : Canonical p) (code : Linked p I start opText) (deep : 8 ≤ depth)
    (h : Wiping p H sp g depth I start first q link sig key cost r 4 s) (loaded : Loaded q sig r)
    (two : r 2 = word key.length) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Calls maker (checkSig + 1221) sp g) (held q link sig key)
        cost u ∧ q.At key sig u.regs := by
  obtain ⟨ready, keep, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  clear_step user seat text code at_ 984
  clear_step user seat text code at_ 1000
  rename_i m _
  have k1 : readLE m (sp + 416) 8 = q.key := seat.holds (416, 8, q.key) (by simp)
  have k2 : readLE m (sp + 392) 8 = q.keyCap := seat.holds (392, 8, q.keyCap) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, k1, k2]
  exact ⟨ready.get user (q := 416) (by decide), ready.get user (q := 392) (by decide),
    below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), rfl, (keep 2 (by decide) (by decide)).trans two,
    rfl, (keep 0 (by decide) (by decide)).trans loaded.slice.1,
    (keep 3 (by decide) (by decide)).trans loaded.slice.2.1,
    (keep 1 (by decide) (by decide)).trans loaded.slice.2.2,
    (keep 9 (by decide) (by decide)).trans loaded.engine⟩

/-- The parts of the frame that hold the two copies. -/
def copies : List (Nat × Nat) := [(424, 288), (728, 288)]

/-- The words that the copies keep. The words `r` are the results of the
constructor. -/
abbrev kept (q : SigParse.Args) (link : Word) (sig : List UInt8) : Fields :=
  [(352, 8, word sig.length), (1056, 8, link), (1096, 8, q.vm)]

/-- The loop of the first copy, after `n` rounds. The constructor returned the
error `e`, `v`. -/
abbrev First (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig : List UInt8) (e v : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1104 copies p H sp g depth I start first (kept q link sig) e v 0 728 m0 (checkSig + 1238)
    (checkSig + 1289)

/-- The loop of the second copy, after `n` rounds. -/
abbrev Second (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig : List UInt8) (e v : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1104 copies p H sp g depth I start first (kept q link sig) e v 728 424 m0
    (checkSig + 1329) (checkSig + 1381)

/-- One round of the first copy. -/
theorem copyFirst (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    (h : First p H sp g depth I start first q link sig e v m0 n s) :
    CheckedArrives p s
      (First p H sp g depth I start first q link sig e v m0 (n + 1)) := by
  interval_cases n
  · move_round user h code 0 1 2 3
  · move_round user h code 4 5 6 7
  · move_round user h code 8 9 10 11
  move_round user h code 12 13 14 15

/-- One round of the second copy. -/
theorem copySecond (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    (h : Second p H sp g depth I start first q link sig e v m0 n s) :
    CheckedArrives p s
      (Second p H sp g depth I start first q link sig e v m0 (n + 1)) := by
  interval_cases n
  · move_round user h code 0 1 2 3
  · move_round user h code 4 5 6 7
  · move_round user h code 8 9 10 11
  move_round user h code 12 13 14 15

/-- The end of the first copy starts the second one. -/
theorem copyNext (user : Canonical p) (code : Linked p I start opText)
    (h : First p H sp g depth I start first q link sig e v m0 4 s) :
    CheckedArrives p s fun u => Copied sp 0 728 m0 u.mem 36 ∧
      Second p H sp g depth I start first q link sig e v u.mem 0 u := by
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  move_step user seat moved text code from_ at_ 16
  move_step user seat moved text code from_ at_ 17
  x86_block text 1329
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, moved,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, .zero, err, rfl, rfl,
    rfl⟩

/-- After the second copy the opcode looks at the error. -/
theorem copyEnd (user : Canonical p) (code : Linked p I start opText)
    (h : Second p H sp g depth I start first q link sig e v m0 4 s) :
    CheckedArrives p s fun u => Copied sp 728 424 m0 u.mem 36 ∧
      ReadyIn 1104 copies p H sp g depth I start first
        (Runs (if e = 0 then checkSig + 1404 else checkSig + 1431) sp g) (kept q link sig) 0 u ∧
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
theorem giveUp (user : Canonical p) (code : Linked p I start opText) {area : List (Nat × Nat)}
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1431) sp g)
      (kept q link sig) cost s) (error : s.regs 0 ≠ 0) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Fails 1064 sp g link t ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1056) 8 = link := h.locals.holds (1056, 8, link) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, error⟩

/-- The opcode calls the verify method on the last copy. -/
theorem invoke (user : Canonical p) (code : Linked p I start opText) {area : List (Nat × Nat)}
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1404) sp g)
      (kept q link sig) cost s) (fine : s.regs 0 = 0) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      ReadyIn 1104 area p H sp g depth I start first
        (Calls dispatch (checkSig + 2331) sp g) (kept q link sig) cost u ∧
        u.regs 0 = sp + word 424 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user (q := 1096) (by decide), h.get user (q := 352) (by decide), ?_⟩
  x86_block text
  simp only [fine]
  rw [ite_eq_left (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl⟩

end BtcLean.Impl.ISA.X86.OpTapscript
