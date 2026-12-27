import BtcLean.Impl.ISA.X86.ConstructBlocks
import BtcLean.Impl.ISA.X86.ExecuteObjectGroup
import BtcLean.Impl.ISA.X86.OpCheckSigFacts

/-!
  # The first blocks of btcd's CHECKSIG opcode on x86-64

  The blocks start after both pops, when the key is in the frame and the
  signature is in registers. The opcode clears two records and calls the
  constructor of the base verifier for a legacy script, or the one for a
  version-zero witness program. An empty signature has its own path, on which
  btcd only checks the encoding of the key.

  Checked claims:
  * The opcode passes the key, the signature and the engine on.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_loaded flagWord_separator)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

/-- The linked address of the opcode. -/
abbrev here : Word := btcdAMD64OpcodeCheckSigBase

/-- The frame of the opcode and its five argument slots. -/
abbrev layout : Layout := ⟨1056, 40⟩

/-- The known words of the frame after both pops: the return address, the
engine and the key slice. -/
abbrev popped (q : Args) (link : Word) (key : List UInt8) : Fields :=
  [(1056, 8, link), (1096, 8, q.vm), (392, 8, q.keyCap), (360, 8, word key.length),
    (416, 8, q.key)]

/-- The known words of the frame during the check: the return address, the
engine and the length of the signature. -/
abbrev saved (q : Args) (link : Word) (sig : List UInt8) : Fields :=
  [(1056, 8, link), (1096, 8, q.vm), (352, 8, word sig.length)]

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth index : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Args} {cur : Cursor}
  {flags : Script.Flags} {script sig key : List UInt8} {w : Bool} {C : Word → Prop}

/-- The registers after both pops. The second pop had no error. -/
structure Entry (sp g : Word) (q : Args) (sig : List UInt8) (s : State) : Prop where
  /-- Execution is after the second pop. -/
  run : Runs (here + 113) sp g s
  /-- The signature slice. -/
  slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap
  /-- The nil error. -/
  fine : s.regs 7 = 0

/-- The opcode tests that there is no Taproot context and tests the length of the
signature. -/
private theorem probe (h : Kept p H layout sp g depth I start first
      ((352, 8, word sig.length) :: popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 442) sp g s)
    (given : Facts p H ⟨sp, depth, layout.top⟩ first q cur flags script sig key index C)
    (regs : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap ∧
      s.regs 9 = q.vm) :
    CheckedArrives p s fun u =>
      Runs (here + if sig.length = 0 then 2743 else 461) sp g u ∧
      Kept p H layout sp g depth I start first ((352, 8, word sig.length) :: popped q link key) 0
        u.mem ∧
      u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap ∧ u.regs 9 = q.vm := by
  obtain ⟨a0, a3, a1, a9⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have len : (word sig.length = 0) = (sig.length = 0) := by
    have := given.short.2
    exact propext (word_eq_iff (b := 0) (by omega) (by decide))
  have empty : readLE s.mem (q.vm + 424) 8 = 0 := by
    have same := h.load given.untapped.1 0 8 (by decide)
    rw [BitVec.add_zero] at same
    exact same.trans given.untapped.2
  refine from_pc run.pc ?_
  go_step text run [a9, empty]
  refine ⟨user.read given.untapped.1.1, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  simp only [a3, beq_iff_eq, len]
  by_cases zero : sig.length = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
      a0, a3, a1, a9⟩
  rw [ite_eq_right zero, ite_eq_right zero]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    a0, a3, a1, a9⟩

/-- The opcode saves the signature slice. An empty signature has its own
path. -/
theorem select (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start first (popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (given : Facts p H ⟨sp, depth, layout.top⟩ first q cur flags script sig key index C)
    (program : Source p H ⟨sp, depth, layout.top⟩ first (q.vm + 392) 8) :
    CheckedArrives p s fun u =>
      Runs (here + if sig.length = 0 then 2743 else 461) sp g u ∧
      Kept p H layout sp g depth I start first ((352, 8, word sig.length) :: popped q link key) 0
        u.mem ∧
      u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap ∧ u.regs 9 = q.vm := by
  obtain ⟨run, ⟨a0, a3, a1⟩, a7⟩ := entry
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have clear : (((flagWord flags).truncate 32).zeroExtend 64).getLsbD 20 = false := by
    rw [flagWord_loaded]
    have zero := flagWord_separator flags
    generalize flagWord flags = w at zero ⊢
    bv_decide
  refine from_pc run.pc ?_
  x86_block text
  simp only [a7]
  rw [ite_eq_right (by decide)]
  go_store user code h text run 368 8 q.sigCap a1
  go_store user code h text run 408 8 q.sig a0
  go_store user code h text run 352 8 (word sig.length) a3
  go_forget h ((352, 8, word sig.length) :: popped q link key)
  have word_ := h.load given.flagsAt.1 0 4 (by decide)
  rw [BitVec.add_zero] at word_
  go_step text run [known% h 1096 8 (q.vm)]
  refine ⟨h.get user 1096 8 (by decide), user.read program.1, ?_⟩
  split
  · exact probe h code user ⟨rfl, run.stack, run.thread, run.low, run.high⟩ given
      ⟨a0, a3, a1, rfl⟩
  go_step text run [word_.trans given.flagsAt.2]
  refine ⟨user.read given.flagsAt.1.1, ?_⟩
  rw [clear, ite_eq_left (by decide)]
  exact probe h code user ⟨rfl, run.stack, run.thread, run.low, run.high⟩ given ⟨a0, a3, a1, rfl⟩

/-- The opcode clears the record of the active verifier. -/
theorem clear (h : Kept p H layout sp g depth I start first
      ((352, 8, word sig.length) :: popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 461) sp g s)
    (regs : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap ∧
      s.regs 9 = q.vm) :
    CheckedArrives p s fun u => Runs (here + 512) sp g u ∧
      Kept p H layout sp g depth I start first ((352, 8, word sig.length) :: popped q link key) 0
        u.mem ∧
      u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap ∧ u.regs 9 = q.vm := by
  obtain ⟨a0, a3, a1, a9⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user code h text run 424 432 []
  go_wipe user code h text run 440 448 []
  go_wipe user code h text run 456 464 []
  go_wipe user code h text run 472 480 []
  go_step text run []
  go_wipe user code h text run 488 496 []
  go_wipe user code h text run 504 512 []
  go_wipe user code h text run 520 528 []
  go_wipe user code h text run 536 544 []
  go_step text run []
  go_wipe user code h text run 552 560 []
  go_wipe user code h text run 568 576 []
  go_wipe user code h text run 584 592 []
  go_wipe user code h text run 600 608 []
  go_step text run []
  go_wipe user code h text run 616 624 []
  go_wipe user code h text run 632 640 []
  go_wipe user code h text run 648 656 []
  go_wipe user code h text run 664 672 []
  go_step text run []
  go_wipe user code h text run 680 688 []
  go_wipe user code h text run 696 704 []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    a0, a3, a1, a9⟩

/-- The opcode takes the path of a legacy script or the one of a version-zero
witness program. -/
theorem route (h : Kept p H layout sp g depth I start first
      ((352, 8, word sig.length) :: popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 512) sp g s)
    (program : Source p H ⟨sp, depth, layout.top⟩ first (q.vm + 392) 8 ∧
      (readLE first (q.vm + 392) 8 ≠ 0 ↔ w = true))
    (version : w = true → Source p H ⟨sp, depth, layout.top⟩ first (q.vm + 384) 8 ∧
      readLE first (q.vm + 384) 8 = 0)
    (regs : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap ∧
      s.regs 9 = q.vm) :
    CheckedArrives p s fun u => Runs (here + if w then 1456 else 1921) sp g u ∧
      Kept p H layout sp g depth I start first ((352, 8, word sig.length) :: popped q link key) 0
        u.mem ∧
      u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap ∧ u.regs 9 = q.vm := by
  obtain ⟨a0, a3, a1, a9⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have load {b : Word} (source : Source p H ⟨sp, depth, layout.top⟩ first b 8) :=
    h.load source 0 8 (by decide)
  simp only [BitVec.add_zero] at load
  go_step text run [a9, load program.1]
  refine ⟨user.read program.1.1, ?_⟩
  cases w
  · have none : readLE first (q.vm + 392) 8 = 0 := by simpa using program.2
    rw [none, ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
      a0, a3, a1, a9⟩
  rw [ite_eq_right (by simpa using program.2.mpr rfl)]
  have zero := version rfl
  go_step text run [a9, load zero.1, zero.2]
  refine ⟨user.read zero.1.1, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    a0, a3, a1, a9⟩

set_option maxHeartbeats 400000 in
-- The proof runs the same twenty stores on both paths.
/-- The opcode clears the result record and calls the verifier constructor. -/
theorem begin (h : Kept p H layout sp g depth I start first
      ((352, 8, word sig.length) :: popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + if w then 1456 else 1921) sp g s)
    (regs : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap ∧
      s.regs 9 = q.vm) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved q link sig) 0 m ∧
      Enters (SigParse.Construct.here w) (here + if w then 1545 else 2010) sp g m u ∧
      q.At key sig u.regs := by
  obtain ⟨a0, a3, a1, a9⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  cases w <;> simp only [SigParse.Construct.here, Bool.false_eq_true, ↓reduceIte] at run ⊢
  all_goals
    refine from_pc run.pc ?_
    go_wipe user code h text run 728 736 []
    go_wipe user code h text run 744 752 []
    go_wipe user code h text run 760 768 []
    go_wipe user code h text run 776 784 []
    go_step text run []
    go_wipe user code h text run 792 800 []
    go_wipe user code h text run 808 816 []
    go_wipe user code h text run 824 832 []
    go_wipe user code h text run 840 848 []
    go_step text run []
    go_wipe user code h text run 856 864 []
    go_wipe user code h text run 872 880 []
    go_wipe user code h text run 888 896 []
    go_wipe user code h text run 904 912 []
    go_step text run []
    go_wipe user code h text run 920 928 []
    go_wipe user code h text run 936 944 []
    go_wipe user code h text run 952 960 []
    go_wipe user code h text run 968 976 []
    go_step text run []
    go_wipe user code h text run 984 992 []
    go_wipe user code h text run 1000 1008 []
    go_step text run [known% h 416 8 (q.key), known% h 360 8 (word key.length),
      known% h 392 8 (q.keyCap), a0, a3, a1]
    refine ⟨h.get user 416 8 (by decide), h.get user 360 8 (by decide),
      h.get user 392 8 (by decide), h.below user deep, ?_⟩
    go_forget h (saved q link sig)
    exact ⟨by dsimp only; decide, _, .refl, _, h,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
      rfl, a9⟩

/-- For an empty signature the opcode asks for the encoding check of the
key. -/
theorem empty (h : Kept p H layout sp g depth I start first
      ((352, 8, word sig.length) :: popped q link key) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2743) sp g s) (at_ : s.regs 9 = q.vm) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved q link sig) 0 m ∧
      Enters btcdAMD64CheckPubKeyEncodingBase (here + 2775) sp g m u ∧ u.regs 0 = q.vm ∧
      u.regs 1 = word key.length := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 416 8 (q.key), known% h 360 8 (word key.length),
    known% h 392 8 (q.keyCap), at_]
  refine ⟨h.get user 416 8 (by decide), h.get user 360 8 (by decide),
    h.get user 392 8 (by decide), h.below user deep, ?_⟩
  go_forget h (saved q link sig)
  exact ⟨by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The nil error of the encoding check leads to the push of false. -/
theorem pass (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) {l : Fields} {cost : Nat}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (run : Runs (here + 2775) sp g s) (fine : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs (here + 2793) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [fine]
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
