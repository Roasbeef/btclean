import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.FrameBeside
import BtcLean.Impl.ISA.X86.OpTapscriptStart

/-!
  # The rules before a tapscript signature check in btcd on x86-64

  btcd first charges a signature that is not empty to the budget of the input.
  Then it looks at the length of the key. An empty key is an error. With a policy
  flag a key of an unknown length is an error too. All three errors are script
  errors, which the opcode builds in its frame.

  Checked claims:
  * The opcode lowers the budget by 50 and fails if it was smaller.
  * The opcode refuses an empty key, and a key of unknown length only under the
    policy flag.
  * Every error returns to the caller of the opcode.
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

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : SigParse.Args} {l : Fields}
  {sig key : List UInt8} {w : BitVec 32}

/-- The policy flag that forbids keys of an unknown length. -/
def discourages (m : Memory) (vm : Word) : Bool := (readLE m vm 4).getLsbD 19

/-- A signature lowers the budget. -/
theorem tally (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 565) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (at_ : s.regs 2 = x)
    (budget : Budget p H ⟨sp, depth, 1104⟩ I first x w) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start (tallied first x (w - 50))
        (Runs (if w.toInt < 50 then checkSig + 588 else checkSig + 692) sp g) (held q link sig key)
        cost u ∧ Loaded q sig u.regs := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have next := budget.charge (w - 50) seat
  replace budget := budget.now seat (by change ∀ r ∈ opArea, r.1 + r.2 ≤ 1104; decide)
  have sign : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (w - 50)) : BitVec 32).toInt < 0) =
      (w.toInt < 50) := by
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (w - 50)) = w - 50 by bv_decide,
      show (0 : Int) = (0 : BitVec 32).toInt from rfl, ← BitVec.slt_iff_toInt_lt, budget.spent,
      decide_eq_true_iff]
  have less : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 w)) + -50 : Word)) = (w - 50).zeroExtend 64 := by bv_decide
  x86_block text
  simp only [zeroAdd, at_, budget.value, less]
  refine ⟨user.read budget.read, user.write budget.write, ?_⟩
  replace text := code.now next.frame
  dsimp only at text
  change CheckedArrives p ⟨_, _, _, tallied s.mem x (w - 50), _⟩ _
  x86_block text
  simp only [decide_eq_true_eq, sign]
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small, ite_eq_left small]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, next⟩,
      ⟨loaded.slice, loaded.engine⟩⟩
  rw [ite_eq_right small, ite_eq_right small]
  x86_block text
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, next⟩,
    ⟨loaded.slice, loaded.engine⟩⟩

/-- The next place after the rules for the key. -/
def ruled (discourage : Bool) (key : List UInt8) : Word :=
  if key = [] then checkSig + 847
  else if key.length ≠ 32 ∧ discourage then checkSig + 730 else checkSig + 938

/-- The length of a list decides whether it is empty. -/
theorem empty_word {bytes : List UInt8} (short : bytes.length < 2 ^ 64) :
    (word bytes.length = 0) = (bytes = []) := by
  rw [← List.length_eq_zero_iff]
  refine propext ⟨fun nil => ?_, fun nil => by rw [nil]; rfl⟩
  have := congrArg BitVec.toNat nil
  rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this

/-- The opcode applies the rules for the key. -/
theorem rules (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 692) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (flags : Span (fun x => p.readable x ∧ I x) q.vm 4)
    (short : key.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Runs (ruled (discourages start q.vm) key) sp g)
        (held q link sig key) cost u ∧
        (key ≠ [] → Loaded q sig u.regs ∧ u.regs 2 = word key.length ∧
          (¬(key.length ≠ 32 ∧ discourages start q.vm) → u.regs 6 = 0)) := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 360) 8 = word key.length :=
    seat.holds (360, 8, word key.length) (by simp)
  have bits : readLE s.mem (q.vm + 0) 4 = readLE start q.vm 4 :=
    (congrArg (readLE s.mem · 4) (addZero _)).trans (seat.frame.read (flags.mono fun _ h => h.2))
  have full : (word key.length = 32) = (key.length = 32) := by
    refine propext ⟨fun same => ?_, fun same => by rw [same]; rfl⟩
    have := congrArg BitVec.toNat same
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this
  unfold ruled
  x86_block text
  simp only [zeroAdd, run.stack, size, beq_iff_eq, empty_word short]
  refine ⟨h.get user (q := 360) (by decide), ?_⟩
  by_cases nil : key = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      fun some => absurd nil some⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  x86_block text
  simp only [beq_iff_eq, full]
  by_cases known : key.length = 32
  · rw [ite_eq_left known, ite_eq_right (by simp [known])]
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      fun _ => ⟨⟨loaded.slice, loaded.engine⟩, rfl, fun _ => rfl⟩⟩
  rw [ite_eq_right known]
  x86_block text
  simp only [zeroAdd, loaded.engine, bits]
  refine ⟨(congrArg (UserSpan p.readable · 4) (addZero q.vm)).mpr
    (user.read (flags.mono fun _ h => h.1)), ?_⟩
  have bit : (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE start q.vm 4))).getLsbD 19 =
      discourages start q.vm := by
    unfold discourages
    generalize readLE start q.vm 4 = v
    bv_decide
  simp only [bit]
  cases policy : discourages start q.vm with
  | true =>
    rw [ite_eq_right (by decide), ite_eq_left ⟨known, rfl⟩]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      fun _ => ⟨⟨loaded.slice, loaded.engine⟩, rfl, fun no => absurd ⟨known, rfl⟩ no⟩⟩
  | false =>
    rw [ite_eq_left (by decide), ite_eq_right (by simp)]
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      fun _ => ⟨⟨loaded.slice, loaded.engine⟩, rfl, fun _ => rfl⟩⟩

/-- The key passed the rules. An empty signature needs no verifier. -/
theorem choose (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 938) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length) (fine : s.regs 6 = 0)
    (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first
        (Runs (if sig = [] then checkSig + 956 else checkSig + 1132) sp g) (held q link sig key)
        cost u ∧ Loaded q sig u.regs ∧ u.regs 2 = word key.length := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [fine]
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [loaded.slice.2.1]
  have none : word sig.length = 0 ↔ sig = [] := iff_of_eq (empty_word short)
  by_cases nil : sig = []
  · rw [ite_eq_right (by simpa using none.mpr nil), ite_eq_left nil]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, two⟩
  rw [ite_eq_left (by simpa using none.not.mpr nil), ite_eq_right nil]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
    ⟨loaded.slice, loaded.engine⟩, two⟩

/-- The opcode builds an error without a description. The places are those of the
budget and of the empty key. -/
theorem raisePlain (user : Canonical p) (code : Linked p I start opText) {k : Nat × Nat}
    (place : k ∈ [(588, 629), (847, 888)]) (deep : 8 ≤ depth)
    (h : InOp p H sp g depth I start first (Runs (checkSig + word k.1) sp g) (held q link sig key)
      cost s) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Calls btcdAMD64ConvTBase (checkSig + word k.2) sp g)
        (held q link sig key) cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 1016 := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine Taproot.put user seat code 1016 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    have seat := seat.forget (l' := held q link sig key) fun _ => .tail _
    x86_block text
    simp only [zeroAdd, run.stack]
    refine putPair user seat code 1024 (of_decide_eq_true rfl) (by decide) fun m1 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
      .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The opcode builds the error for a key of an unknown length. -/
theorem raiseUnknown (user : Canonical p) (code : Linked p I start opText) (deep : 8 ≤ depth)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 730) sp g) (held q link sig key)
      cost s) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Calls btcdAMD64ConvTBase (checkSig + 789) sp g)
        (held q link sig key) cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 1016 := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1016 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := held q link sig key) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1024 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := held q link sig key) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1032 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := held q link sig key) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The error of the budget leaves the opcode. -/
theorem leaveBudget (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 629) sp g) (held q link sig key) cost
      s) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 1064) g t ∧ t.regs 0 ≠ 0 ∧
      t.mem = s.mem := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1056) 8 = link := seat.holds (1056, 8, link) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user (q := 368) (by decide), h.get user (q := 352) (by decide),
    h.get user (q := 1096) (by decide), h.get user (q := 408) (by decide), ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- The errors of the key leave the opcode. -/
theorem leaveKey (user : Canonical p) (code : Linked p I start opText) {k : Nat}
    (place : k ∈ [789, 888])
    (h : InOp p H sp g depth I start first (Runs (checkSig + word k) sp g) (held q link sig key)
      cost s) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 1064) g t ∧ t.regs 0 ≠ 0 ∧
      t.mem = s.mem := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1056) 8 = link := seat.holds (1056, 8, link) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine ⟨h.get user (q := 368) (by decide), h.get user (q := 360) (by decide),
      h.get user (q := 352) (by decide), h.get user (q := 1096) (by decide),
      h.get user (q := 408) (by decide), ?_⟩
    x86_block text
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩
  dsimp only [word]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user (q := 368) (by decide), h.get user (q := 360) (by decide),
    h.get user (q := 352) (by decide), h.get user (q := 1096) (by decide),
    h.get user (q := 408) (by decide), ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.OpTapscript
