import BtcLean.Impl.ISA.TapscriptEngine
import BtcLean.Impl.ISA.TapscriptGiven
import BtcLean.Impl.ISA.X86.OpCheckSigStart
import BtcLean.Impl.ISA.X86.TapscriptClear

/-!
  # btcd's CHECKSIG opcode selects tapscript on x86-64

  After both pops the opcode reads the witness program and the context of the
  script path from the engine. In tapscript the engine has a witness program of
  a version other than zero, and a context. The opcode then clears the record of
  the active verifier. The checks of an empty legacy signature do not apply.

  Checked claims:
  * The opcode keeps the key, the signature and the engine.
  * A signature that is not empty leads to the count of signature operations, and
    an empty signature leads to the rules for the key.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (popped Entry)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- The linked address of the opcode. -/
abbrev checkSig : Word := btcdAMD64OpcodeCheckSigBase

/-- The code of the opcode. -/
abbrev opText : Word × Array (BitVec 8) := (checkSig, btcdAMD64OpcodeCheckSig)

/-- The parts of the stack that the opcode may change. -/
def opArea : List (Nat × Nat) := [(0, 1056), (1064, 40)]

/-- The state of the opcode with one control state. -/
abbrev InOp := ReadyIn 1104 opArea

/-- The words of the frame during the choice of the verifier. -/
abbrev held (q : SigParse.Args) (link : Word) (sig key : List UInt8) : Fields :=
  (352, 8, word sig.length) :: (408, 8, q.sig) :: (368, 8, q.sigCap) :: popped q link key

/-- The signature and the engine are in registers. -/
structure Loaded (q : SigParse.Args) (sig : List UInt8) (r : Nat → Word) : Prop where
  /-- The signature slice. -/
  slice : r 0 = q.sig ∧ r 3 = word sig.length ∧ r 1 = q.sigCap
  /-- The engine. -/
  engine : r 9 = q.vm

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : SigParse.Args} {l : Fields}
  {sig key : List UInt8} {R : Nat → State → Prop}

/-- A loop of four rounds. -/
theorem fourRounds (step : ∀ t n, n < 4 → R n t → CheckedArrives p t (R (n + 1))) (h : R 0 s) :
    Served p lib (R 4) s :=
  .block (step s 0 (by decide) h) fun t h => .block (step t 1 (by decide) h) fun t h =>
    .block (step t 2 (by decide) h) fun t h => .block (step t 3 (by decide) h) fun _ h => .done h

/-- The opcode saves the signature slice. -/
theorem save (user : Canonical p) (code : Linked p I start opText) (entry : Entry sp g q sig s)
    (h : GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (popped q link key) cost
      s.mem) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Runs (checkSig + 146) sp g) (held q link sig key) cost u ∧
        u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap := by
  obtain ⟨run, ⟨a0, a3, a1⟩, a7⟩ := entry
  refine from_pc run.pc ?_
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [a7]
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  refine Taproot.put user h code 368 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine Taproot.put user seat code 408 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine Taproot.put user seat code 352 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, a0, a3, a1⟩

/-- In tapscript the opcode starts the loop that clears the record. -/
theorem select (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 146) sp g) (held q link sig key)
      cost s)
    (slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Runs (checkSig + 475) sp g) (held q link sig key) cost u ∧
        Loaded q sig u.regs ∧ u.regs 2 = sp + word 424 ∧ u.regs 10 = word 4 := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have wide := field user engine.program 8 8 (by decide)
  rw [BitVec.add_assoc, show (384 : Word) + word 8 = 392 by decide] at wide
  have at_ : readLE s.mem (sp + 1096) 8 = q.vm := seat.holds (1096, 8, q.vm) (by simp)
  have w1 : readLE s.mem (q.vm + 392) 8 = _ := seat.frame.read wide.2
  have w2 : readLE s.mem (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  x86_block text
  simp only [zeroAdd, run.stack, at_, w1]
  refine ⟨h.get user (q := 1096) (by decide), wide.1, ?_⟩
  rw [ite_eq_left (by simpa using engine.witness)]
  x86_block text
  simp only [zeroAdd, w2]
  refine ⟨user.read (engine.place.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by simpa using engine.some)]
  x86_block text 475
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
    ⟨slice, rfl⟩, rfl, rfl⟩

/-- The state of the loop after `n` rounds. -/
def Clearing (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig key : List UInt8) (cost n : Nat)
    (s : State) : Prop :=
  InOp p H sp g depth I start first (Runs (if n = 4 then checkSig + 503 else checkSig + 475) sp g)
    (held q link sig key) cost s ∧
    Loaded q sig s.regs ∧ s.regs 2 = sp + word (424 + 64 * n) ∧ s.regs 10 = word (4 - n)

/-- One round of the loop clears 64 bytes, moves the address and counts down. -/
local macro "clear_round " user:ident h:ident code:ident a:num b:num c:num d:num : tactic =>
  `(tactic|
    (obtain ⟨ready, loaded, at_, count⟩ := $h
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
       ⟨loaded.slice, loaded.engine⟩, by simp [X86.put, word, BitVec.add_assoc],
       by simp [X86.put, word]⟩))

/-- One round of the loop. -/
theorem clear (user : Canonical p) (code : Linked p I start opText) (small : n < 4)
    (h : Clearing p H sp g depth I start first q link sig key cost n s) :
    CheckedArrives p s
      (Clearing p H sp g depth I start first q link sig key cost (n + 1)) := by
  interval_cases n
  · clear_round user h code 424 440 456 472
  · clear_round user h code 488 504 520 536
  · clear_round user h code 552 568 584 600
  clear_round user h code 616 632 648 664

/-- The opcode reaches the tapscript case. -/
theorem route (user : Canonical p) (code : Linked p I start opText)
    (h : Clearing p H sp g depth I start first q link sig key cost 4 s)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first
        (Runs (if sig = [] then checkSig + 692 else checkSig + 565) sp g) (held q link sig key)
        cost u ∧
        Loaded q sig u.regs ∧ u.regs 2 = x := by
  obtain ⟨ready, loaded, at_, -⟩ := h
  have run := ready.run
  refine from_pc (run.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  have wide := field user engine.program 8 8 (by decide)
  rw [BitVec.add_assoc, show (384 : Word) + word 8 = 392 by decide] at wide
  have low := field user engine.program 0 8 (by decide)
  rw [show q.vm + 384 + word 0 = q.vm + 384 from BitVec.add_zero _] at low
  clear_step user seat text code at_ 680
  clear_step user seat text code at_ 696
  rename_i m0 _
  have w0 : readLE m0 (q.vm + 384) 8 = _ := seat.frame.read low.2
  have w1 : readLE m0 (q.vm + 392) 8 = _ := seat.frame.read wide.2
  have w2 : readLE m0 (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  x86_block text
  simp only [zeroAdd, loaded.engine, w1]
  refine ⟨wide.1, ?_⟩
  rw [ite_eq_right (by simpa using engine.witness)]
  x86_block text
  simp only [zeroAdd, loaded.engine, w0]
  refine ⟨low.1, ?_⟩
  rw [ite_eq_right (by simpa using engine.version)]
  x86_block text
  simp only [zeroAdd, loaded.engine, w2]
  refine ⟨user.read (engine.place.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by simpa using engine.some)]
  x86_block text
  simp only [loaded.slice.2.1]
  have none : (word sig.length = 0) = (sig = []) := by
    rw [← List.length_eq_zero_iff]
    refine propext ⟨fun nil => ?_, fun nil => by rw [nil]; rfl⟩
    have := congrArg BitVec.toNat nil
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this
  simp only [beq_iff_eq, none]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
    ⟨loaded.slice, loaded.engine⟩, rfl⟩

end BtcLean.Impl.ISA.X86.OpTapscript
