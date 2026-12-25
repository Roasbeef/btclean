import BtcLean.Impl.ISA.X86.ExecuteObjectMove
import BtcLean.Impl.ISA.X86.OpCheckSigStart
import BtcLean.Impl.ISA.X86.SegwitObjectMove

/-!
  # The blocks of btcd's CHECKSIG opcode after the constructor on x86-64

  The opcode copies the new verifier to its place. Without an error it calls
  the verify method. After an error it asks errors.As whether this is a script
  error. If so, it returns the error. Otherwise the answer is false.

  Checked claims:
  * The copy holds the tag and the fields of the verifier.
  * Every path reaches the test of the answer, or returns the error.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tag value : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Args} {sig key code' : List UInt8}
  {c : BaseVerify.Call} {method : UInt8} {w : Bool}

/-- A word of the active verifier is the word of the result record. -/
theorem moved_word (m : Memory) (sp : Word) (i : Nat) (fit : i < 36) :
    readLE (Execute.verifierMoves m sp) (sp + 424 + word (8 * i)) 8 =
      readLE m (sp + word (8 * i)) 8 := by
  unfold Execute.verifierMoves
  rw [Execute.copyFields_slot _ _ _ 36 le_rfl i fit, Execute.copyFields_slot _ _ _ 36 le_rfl i fit]

/-- The low byte of a word. -/
theorem read_byte (m : Memory) (a : Word) : readLE m a 1 = readLE m a 8 &&& 255 := by
  simp only [readLE]
  bv_decide

/-- The low half of a word. -/
theorem read_half (m : Memory) (a : Word) : readLE m a 4 = readLE m a 8 &&& 0xffffffff := by
  simp only [readLE]
  bv_decide

/-- The active verifier holds the tag and the fields of the result. -/
theorem moved {m : Memory} (tag : readLE m sp 1 = value)
    (holds : Holds m (sp + 8) (c.fields code' sig key method)) :
    readLE (Execute.verifierMoves m sp) (sp + word 424) 1 = value ∧
      Holds (Execute.verifierMoves m sp) (sp + word 424 + 8)
        (c.fields code' sig key method) := by
  have at_ (i : Nat) (fit : i < 35) :
      readLE (Execute.verifierMoves m sp) (sp + word 424 + 8 + word (8 * i)) 8 =
        readLE m (sp + 8 + word (8 * i)) 8 := by
    have same := moved_word m sp (i + 1) (by omega)
    have up (b : Word) : b + word (8 * (i + 1)) = b + 8 + word (8 * i) := by
      rw [word, word, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rwa [up, up] at same
  refine ⟨?_, fun f mem => ?_⟩
  · have same := moved_word m sp 0 (by decide)
    rw [Nat.mul_zero, show sp + 424 + word 0 = sp + word 424 from BitVec.add_zero _,
      show sp + word 0 = sp from BitVec.add_zero _] at same
    rw [read_byte, same, ← read_byte]
    exact tag
  have value := holds f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (at_ 0 (by decide)).trans value
  · exact (at_ 1 (by decide)).trans value
  · exact (at_ 2 (by decide)).trans value
  · exact (at_ 4 (by decide)).trans value
  · exact (at_ 5 (by decide)).trans value
  · exact (at_ 6 (by decide)).trans value
  · exact (at_ 7 (by decide)).trans value
  · exact (at_ 8 (by decide)).trans value
  · exact (at_ 9 (by decide)).trans value
  · exact (at_ 10 (by decide)).trans value
  · exact (at_ 11 (by decide)).trans value
  · exact (at_ 12 (by decide)).trans value
  refine Eq.trans ?_ value
  have same := at_ 13 (by decide)
  change readLE _ (sp + word 424 + 8 + word 104) 8 = readLE m (sp + 8 + word 104) 8 at same
  change readLE _ (sp + word 424 + 8 + word 104) 4 = readLE m (sp + 8 + word 104) 4
  rw [read_half, same, ← read_half]

/-- For a witness program the opcode tests the error of the constructor and the
pointer to the cached hashes. -/
private theorem test (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 1722) sp g s)
    (hashes : Source p H ⟨sp, depth, layout.top⟩ first (q.vm + 96) 8 ∧
      readLE first (q.vm + 96) 8 ≠ 0) :
    CheckedArrives p s fun u => Runs (here + if s.regs 0 = 0 then 2318 else 2214) sp g u ∧
      u.mem = s.mem ∧ u.regs 7 = s.regs 0 ∧ u.regs 6 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  have cached := h.load hashes.1 0 8 (by decide)
  rw [BitVec.add_zero] at cached
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  by_cases nil : s.regs 0 = 0
  · rw [ite_eq_left (by simpa using nil), ite_eq_left nil]
    go_step text run [known% h 1096 8 (q.vm), cached]
    refine ⟨h.get user 1096 8 (by decide), user.read hashes.1.1, ?_⟩
    rw [ite_eq_left (by simpa using hashes.2)]
    go_step text run [known% h 352 8 (word sig.length)]
    refine ⟨h.get user 352 8 (by decide), ?_⟩
    go_step text run []
    rw [ite_eq_left (by simpa using nil)]
    go_step text run []
    rw [ite_eq_left (by simpa using nil)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
      rfl, rfl⟩
  rw [ite_eq_right (by simpa using nil), ite_eq_right nil]
  go_step text run [known% h 1096 8 (q.vm)]
  refine ⟨h.get user 1096 8 (by decide), ?_⟩
  go_step text run [known% h 352 8 (word sig.length)]
  refine ⟨h.get user 352 8 (by decide), ?_⟩
  go_step text run []
  rw [ite_eq_right (by simpa using nil)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl⟩

/-- The opcode copies the result to the active verifier and tests the
error. -/
theorem copy (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + if w then 1545 else 2010) sp g s)
    (hashes : w = true → Source p H ⟨sp, depth, layout.top⟩ first (q.vm + 96) 8 ∧
      readLE first (q.vm + 96) 8 ≠ 0) :
    CheckedArrives p s fun u => Runs (here + if s.regs 0 = 0 then 2318 else 2214) sp g u ∧
      Kept p H layout sp g depth I start first (saved q link sig) cost u.mem ∧
      u.mem = Execute.verifierMoves s.mem sp ∧ u.regs 7 = s.regs 0 ∧ u.regs 6 = s.regs 3 := by
  have read : UserSpan p.readable sp 1104 := by simpa [word] using h.get user 0 1104 (by decide)
  have write : UserSpan p.writable sp 1016 := by
    simpa [word] using h.grant user 0 1016 (by decide)
  have moves {t : State} (mem_ : t.mem = Execute.verifierMoves s.mem sp) :
      Kept p H layout sp g depth I start first (saved q link sig) cost t.mem := by
    rw [mem_]
    refine h.wrote (k := 0) (rs := [(424, 592)])
      (.framed (Execute.verifierMoves_framed s.mem sp) (List.mem_singleton_self _)) (Nat.zero_le _)
      (fun w mem => .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩)
      (of_decide_eq_true rfl) (by decide)
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  · obtain ⟨t, path, pc, mem_, _, stack, _, thread, lo, hi, _, _, t7, t6⟩ :=
      Execute.copiedResult (code.now h.frame) code.1 run.pc run.stack read write
    exact ⟨by rw [run.pc]; decide, t, path, ⟨pc, stack, thread.trans run.thread,
      lo.trans run.low, hi.trans run.high⟩, moves mem_, mem_, t7, t6⟩
  refine arrives_bind (Execute.segwitCopied (code.now h.frame) code.1 run.pc run.stack
    (by simpa using read.field 0 1016 (by decide)) write)
    fun t ⟨pc, mem_, t4, _, t14, lo, hi, t0, t3⟩ => ?_
  refine arrives_mono (test (moves mem_) code user ⟨pc, t4.trans run.stack, t14.trans run.thread,
    lo.trans run.low, hi.trans run.high⟩ (hashes rfl)) fun u ⟨run, mem2, u7, u6⟩ => ?_
  rw [t0] at run u7
  exact ⟨run, by rw [mem2]; exact moves mem_, mem2.trans mem_, u7, u6.trans t3⟩

/-- Without an error the opcode calls the verify method. -/
theorem verify (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2318) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64SigVerifierVerifyBase (here + 2331) sp g s.mem u ∧
      u.regs 0 = sp + word 424 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- Execution at the test of the answer. -/
structure Tested (sp g : Word) (q : Args) (sig : List UInt8) (bit : BitVec 8) (t : State) :
    Prop where
  /-- The place of the test. -/
  run : Runs (here + 2347) sp g t
  /-- The answer. -/
  bit : (t.regs 0).truncate 8 = bit
  /-- The length of the signature. -/
  size : t.regs 3 = word sig.length
  /-- The engine. -/
  engine : t.regs 9 = q.vm

/-- The verdict of the verify method is the answer. -/
theorem settle (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 2331) sp g s) :
    CheckedArrives p s fun u => Tested sp g q sig ((s.regs 0).truncate 8) u ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2347 run [known% h 352 8 (word sig.length), known% h 1096 8 (q.vm)]
  exact ⟨h.get user 352 8 (by decide), h.get user 1096 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩, rfl⟩

/-- After an error the opcode allocates a script error for errors.As. -/
theorem make (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2214) sp g s) (tagAt : s.regs 7 = tag)
    (valueAt : s.regs 6 = value) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        ((720, 8, value) :: (376, 8, tag) :: saved q link sig) cost m ∧
      Enters btcdAMD64NewObjectBase (here + 2245) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 376 8 tag tagAt
  go_store user code h text run 720 8 value valueAt
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The opcode asks errors.As whether the error is a script error. -/
theorem ask (h : Kept p H layout sp g depth I start first
      ((720, 8, value) :: (376, 8, tag) :: saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2245) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64ErrorsAsBase (here + 2277) sp g s.mem u ∧ u.regs 0 = tag ∧
      u.regs 3 = value ∧ u.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧
      u.regs 7 = s.regs 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 720 8 value, known% h 376 8 tag]
  exact ⟨h.get user 720 8 (by decide), h.get user 376 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The opcode returns a script error. -/
theorem raise (h : Kept p H layout sp g depth I start first
      ((720, 8, value) :: (376, 8, tag) :: saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 2277) sp g s)
    (yes : (s.regs 0).truncate 8 = 1#8) :
    CheckedArrives p s fun u => Runs link (sp + word 1064) g u ∧ u.regs 0 = tag ∧
      u.regs 3 = value ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [yes]
  rw [ite_eq_left (by decide)]
  have link' : readLE s.mem (sp + 1056#64) 8 = link := h.holds (1056, 8, link) (by field_mem)
  go_step text run [link', known% h 720 8 value, known% h 376 8 tag]
  exact ⟨h.get user 376 8 (by decide), h.get user 720 8 (by decide),
    h.get user 1048 8 (by decide), h.get user 1056 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial, trivial⟩

/-- After any other error the answer is false. -/
theorem skip (h : Kept p H layout sp g depth I start first
      ((720, 8, value) :: (376, 8, tag) :: saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 2277) sp g s) (no : (s.regs 0).truncate 8 = 0#8) (some : tag ≠ 0) :
    CheckedArrives p s fun u => Tested sp g q sig 0 u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [no]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 376 8 tag, known% h 352 8 (word sig.length),
    known% h 1096 8 (q.vm)]
  refine ⟨h.get user 376 8 (by decide), h.get user 352 8 (by decide),
    h.get user 1096 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some)]
  go_step text 2347 run []
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
