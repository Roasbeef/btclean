import BtcLean.Impl.ISA.X86.FrameCopy
import BtcLean.Impl.ISA.X86.OpTapscriptRules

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

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first m0 : Memory} {s : State} {q : SigParse.Args} {l : Fields}
  {sig key : List UInt8} {r : Nat → Word}

/-- The opcode starts the loop that clears the second record. -/
theorem prepare (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 1132) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Runs (checkSig + 1146) sp g) (held q link sig key)
        cost u ∧ (Loaded q sig u.regs ∧ u.regs 2 = word key.length) ∧
        u.regs 10 = sp + word 728 ∧ u.regs 11 = word 4 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text 1146
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
    ⟨⟨loaded.slice, loaded.engine⟩, two⟩, rfl, rfl⟩

/-- The state of the loop after `n` rounds. -/
def Wiping (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig key : List UInt8) (cost n : Nat)
    (s : State) : Prop :=
  InOp p H sp g depth I start first (Runs (if n = 4 then checkSig + 1174 else checkSig + 1146) sp g)
    (held q link sig key) cost s ∧ (Loaded q sig s.regs ∧ s.regs 2 = word key.length) ∧
    s.regs 10 = sp + word (728 + 64 * n) ∧ s.regs 11 = word (4 - n)

/-- One round of the loop clears 64 bytes, moves the address and counts down. -/
local macro "wipe_round " user:ident h:ident code:ident a:num b:num c:num d:num : tactic =>
  `(tactic|
    (obtain ⟨ready, ⟨loaded, two⟩, at_, count⟩ := $h
     have run := ready.run
     refine from_pc (run.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     clear_step $user seat text $code at_ $a
     clear_step $user seat text $code at_ $b
     clear_step $user seat text $code at_ $c
     clear_step $user seat text $code at_ $d
     x86_block text
     simp only [at_, count]
     exact ⟨by dsimp only; decide, _, .refl,
       ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
       ⟨⟨loaded.slice, loaded.engine⟩, two⟩, by simp [X86.put, word, BitVec.add_assoc],
       by simp [X86.put, word]⟩))

/-- One round of the loop. -/
theorem wipe (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    (h : Wiping p H sp g depth I start first q link sig key cost n s) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link sig key cost (n + 1)) := by
  interval_cases n
  · wipe_round user h code 728 744 760 776
  · wipe_round user h code 792 808 824 840
  · wipe_round user h code 856 872 888 904
  wipe_round user h code 920 936 952 968

/-- The opcode calls the constructor. -/
theorem construct (user : Canonical p) (code : Linked p I start opText) (deep : 8 ≤ depth)
    (h : Wiping p H sp g depth I start first q link sig key cost 4 s) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Calls maker (checkSig + 1221) sp g) (held q link sig key)
        cost u ∧ q.At key sig u.regs := by
  obtain ⟨ready, ⟨loaded, two⟩, at_, -⟩ := h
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
    .asked seat deep (enters% run) (by decide), rfl, two, rfl, loaded.slice.1, loaded.slice.2.1,
    loaded.slice.2.2, loaded.engine⟩

/-- The parts of the frame that hold the two copies. -/
def copies : List (Nat × Nat) := [(424, 288), (728, 288)]

/-- The words that the copies keep. The words `r` are the results of the
constructor. -/
abbrev kept (q : SigParse.Args) (link : Word) (sig : List UInt8) : Fields :=
  [(352, 8, word sig.length), (1056, 8, link), (1096, 8, q.vm)]

/-- A loop that copies a record is after `n` rounds. The constructor returned
the error `e` and `v`. -/
def Moving (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig : List UInt8) (e v : Word)
    (src dst : Nat) (m0 : Memory) (loop done : Nat) (n : Nat) (s : State) : Prop :=
  ReadyIn 1104 copies p H sp g depth I start first
    (Runs (checkSig + word (if n = 4 then done else loop)) sp g) (kept q link sig) 0 s ∧
    Copied sp src dst m0 s.mem (2 * (4 * n)) ∧ (s.regs 0 = e ∧ s.regs 3 = v) ∧
    s.regs 10 = sp + word (src + 64 * n) ∧ s.regs 2 = sp + word (dst + 64 * n) ∧
    s.regs 11 = word (4 - n)

/-- One vector load and store of a copy. -/
local macro "copy_pair " user:ident seat:ident moved:ident text:ident code:ident from_:ident
    at_:ident k:num : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, $from_:ident, $at_:ident]
     refine copyPair (k := $k) $user $seat $moved $code (of_decide_eq_true rfl) (by decide)
       (by decide) (by simp only [word]; try bv_decide) (by simp only [word]; try bv_decide)
       (by simp only [word]; try bv_decide)
       (congrArg (readLE _ · 8) (by simp only [word]; try bv_decide))
       (congrArg (readLE _ · 8) (by simp only [word]; try bv_decide))
       fun _ $seat $moved $text => ?_))

/-- One round of a copy moves 64 bytes and both addresses, and counts down. -/
local macro "copy_round " user:ident h:ident code:ident a:num b:num c:num d:num : tactic =>
  `(tactic|
    (obtain ⟨ready, moved, err, from_, at_, count⟩ := $h
     have run := ready.run
     refine from_pc run.pc ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     copy_pair $user seat moved text $code from_ at_ $a
     copy_pair $user seat moved text $code from_ at_ $b
     copy_pair $user seat moved text $code from_ at_ $c
     copy_pair $user seat moved text $code from_ at_ $d
     x86_block text
     simp only [from_, at_, count]
     exact ⟨by dsimp only; decide, _, .refl,
       ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, moved, err,
       by simp [X86.put, word, BitVec.add_assoc], by simp [X86.put, word, BitVec.add_assoc],
       by simp [X86.put, word]⟩))

/-- One round of the first copy. -/
theorem copyFirst (user : Canonical p) (code : Linked p I start opText) (small : n < 4) {e v : Word}
    (h : Moving p H sp g depth I start first q link sig e v 0 728 m0 1238 1289 n s) :
    CheckedArrives p s
      (Moving p H sp g depth I start first q link sig e v 0 728 m0 1238 1289 (n + 1)) := by
  interval_cases n <;>
    change ReadyIn 1104 copies p H sp g depth I start first (Runs (checkSig + 1238) sp g) _ 0 s ∧
      _ at h
  · copy_round user h code 0 1 2 3
  · copy_round user h code 4 5 6 7
  · copy_round user h code 8 9 10 11
  copy_round user h code 12 13 14 15

/-- One round of the second copy. -/
theorem copySecond (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    {e v : Word} (h : Moving p H sp g depth I start first q link sig e v 728 424 m0 1329 1381 n s) :
    CheckedArrives p s
      (Moving p H sp g depth I start first q link sig e v 728 424 m0 1329 1381 (n + 1)) := by
  interval_cases n <;>
    change ReadyIn 1104 copies p H sp g depth I start first (Runs (checkSig + 1329) sp g) _ 0 s ∧
      _ at h
  · copy_round user h code 0 1 2 3
  · copy_round user h code 4 5 6 7
  · copy_round user h code 8 9 10 11
  copy_round user h code 12 13 14 15

/-- The end of the first copy starts the second one. -/
theorem copyNext (user : Canonical p) (code : Linked p I start opText) {e v : Word}
    (h : Moving p H sp g depth I start first q link sig e v 0 728 m0 1238 1289 4 s) :
    CheckedArrives p s fun u => Copied sp 0 728 m0 u.mem 36 ∧
      Moving p H sp g depth I start first q link sig e v 728 424 u.mem 1329 1381 0 u := by
  change ReadyIn 1104 copies p H sp g depth I start first (Runs (checkSig + 1289) sp g) _ 0 s ∧
    _ at h
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  have run := ready.run
  refine from_pc run.pc ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  copy_pair user seat moved text code from_ at_ 16
  copy_pair user seat moved text code from_ at_ 17
  x86_block text 1329
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, moved,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, .zero, err, rfl, rfl,
    rfl⟩

/-- After the second copy the opcode looks at the error. -/
theorem copyEnd (user : Canonical p) (code : Linked p I start opText) {e v : Word}
    (h : Moving p H sp g depth I start first q link sig e v 728 424 m0 1329 1381 4 s) :
    CheckedArrives p s fun u => Copied sp 728 424 m0 u.mem 36 ∧
      ReadyIn 1104 copies p H sp g depth I start first
        (Runs (if e = 0 then checkSig + 1404 else checkSig + 1431) sp g) (kept q link sig) 0 u ∧
      u.regs 0 = e ∧ u.regs 3 = v := by
  change ReadyIn 1104 copies p H sp g depth I start first (Runs (checkSig + 1381) sp g) _ 0 s ∧
    _ at h
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  have run := ready.run
  refine from_pc run.pc ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  copy_pair user seat moved text code from_ at_ 16
  copy_pair user seat moved text code from_ at_ 17
  x86_block text
  simp only [err.1]
  by_cases fine : e = 0
  · rw [ite_eq_right (by simpa using fine), ite_eq_left fine]
    exact ⟨by dsimp only; decide, _, .refl, moved,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, err⟩
  rw [ite_eq_left (by simpa using fine), ite_eq_right fine]
  exact ⟨by dsimp only; decide, _, .refl, moved,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, err⟩

/-- The error of the constructor leaves the opcode. -/
theorem giveUp (user : Canonical p) (code : Linked p I start opText) {area : List (Nat × Nat)}
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1431) sp g)
      (kept q link sig) cost s) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 1064) g t ∧ t.regs 0 = s.regs 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1056) 8 = link := h.locals.holds (1056, 8, link) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- The opcode calls the verify method on the last copy. -/
theorem invoke (user : Canonical p) (code : Linked p I start opText) {area : List (Nat × Nat)}
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1404) sp g)
      (kept q link sig) cost s) (fine : s.regs 0 = 0) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      ReadyIn 1104 area p H sp g depth I start first
        (Calls btcdAMD64SigVerifierVerifyBase (checkSig + 2331) sp g) (kept q link sig) cost u ∧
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
