import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.OpTapscriptStart
import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.TapscriptCheck

/-!
  # The rules before a tapscript signature check in btcd on RV64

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

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link x : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Operands} {l : Fields}
  {sig key : List UInt8} {w : BitVec 32}

/-- A signature lowers the budget. -/
theorem tally (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 414) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (at_ : s.regs 5 = x) (line : x.toNat % 8 = 0)
    (budget : Budget p H ⟨sp, depth, 1104⟩ I first x w) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start (tallied first x (w - 50))
        (if w.toInt < 50 then checkSig + 442 else checkSig + 512) (held q link sig key) cost u ∧
        Loaded q sig u.regs := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have next := budget.charge (w - 50) seat
  replace budget := budget.now seat (by change ∀ r ∈ opArea, r.1 + r.2 ≤ 1104; decide)
  have sign : ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 w)) + -50 : Word)) : Word).toInt < BitVec.toInt (0 : Word)) =
      (w.toInt < 50) := by
    rw [show BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 w)) + -50 : Word)) = (w - 50).signExtend 64 by bv_decide,
      BitVec.toInt_signExtend_of_le (by decide),
      show BitVec.toInt (0 : Word) = (0 : BitVec 32).toInt from rfl, ← BitVec.slt_iff_toInt_lt,
      budget.spent, decide_eq_true_iff]
  have small : (x + 60).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]
    change (x.toNat + 60) % 2 ^ 64 % 4 = 0
    omega
  rv_window text ex
  simp only [at_, budget.value]
  refine ⟨⟨small, budget.read⟩, ⟨small, budget.write⟩, ?_⟩
  rw [store_low (v := (w - 50).zeroExtend 64) (by bv_decide)]
  replace text := code.now next.frame
  dsimp only at text
  change CheckedArrives p ⟨_, _, tallied s.mem x (w - 50)⟩ _
  rv_window text ex
  simp only [decide_eq_true_eq, sign]
  by_cases few : w.toInt < 50
  · rw [ite_eq_left few, ite_eq_left few]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, next⟩, a0, a1, a2, a6⟩
  rw [ite_eq_right few, ite_eq_right few]
  rv_window text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, next⟩, a0, a1, a2, a6⟩

/-- The next place after the rules for the key. -/
def ruled (discourage : Bool) (key : List UInt8) : Word :=
  if key = [] then checkSig + 622
  else if key.length ≠ 32 ∧ discourage then checkSig + 544 else checkSig + 614

/-- The opcode applies the rules for the key. -/
theorem rules (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 512) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (flags : Span (fun x => p.readable x ∧ I x) q.vm 4)
    (line : q.vm.toNat % 8 = 0) (short : key.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (ruled (discourages start q.vm) key) (held q link sig key)
        cost u ∧ Loaded q sig u.regs ∧ u.regs 5 = word key.length := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 368) 8 = word key.length :=
    seat.holds (368, 8, word key.length) (by simp)
  have full : (word key.length + -32 = 0) = (key.length = 32) := by
    refine propext ⟨fun zero => ?_, fun same => by rw [same]; rfl⟩
    have at_ : word key.length = word 32 := by
      simp only [word] at zero ⊢
      bv_decide
    have := congrArg BitVec.toNat at_
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  have bits : readLE s.mem q.vm 4 = readLE start q.vm 4 :=
    seat.frame.read (flags.mono fun _ h => h.2)
  rv_window text ex
  simp only [h.stack, size]
  refine ⟨h.get (by decide), ?_⟩
  simp only [beq_iff_eq, empty_word short]
  unfold ruled
  by_cases nil : key = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  rv_window text ex
  simp only [beq_iff_eq, full]
  by_cases known : key.length = 32
  · rw [ite_eq_left known, ite_eq_right (by simp [known])]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, rfl⟩
  rw [ite_eq_right known]
  rv_window text ex
  simp only [a6, bits]
  refine ⟨⟨by omega, flags.mono fun _ h => h.1⟩, ?_⟩
  have bit : (readLE start q.vm 4 &&& 524288 == 0) = !discourages start q.vm := by
    unfold discourages
    generalize readLE start q.vm 4 = v
    bv_decide
  rw [bit]
  cases policy : discourages start q.vm with
  | true =>
    rw [ite_eq_right (by decide), ite_eq_left ⟨known, rfl⟩]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, rfl⟩
  | false =>
    rw [ite_eq_left (by decide), ite_eq_right (by simp)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, rfl⟩

/-- The key passed the rules. An empty signature needs no verifier. -/
theorem choose (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 614) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length)
    (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (if sig = [] then checkSig + 684 else checkSig + 834)
        (held q link sig key) cost u ∧ Loaded q sig u.regs ∧ u.regs 5 = word key.length := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rv_window text ex
  rv_window text ex
  simp only [a1, bne_iff_ne, ne_eq, empty_word short]
  by_cases nil : sig = []
  · rw [ite_eq_right (by simpa using nil), ite_eq_left nil]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, five⟩
  rw [ite_eq_left nil, ite_eq_right nil]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, five⟩

/-- The opcode calls the conversion of the error in its frame and expects it back
at `b`. -/
def Raises (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (b : Word) (t : State) : Prop :=
  InOp p H sp g depth I start first btcdRV64ConvTTrampolineBase l cost t ∧ t.regs 1 = b ∧
    t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = sp + word 1024

/-- One store to the error value in the frame. -/
macro "error_step " h:ident seat:ident text:ident ex:ident code:ident o:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [($h).stack]
     refine Taproot.put $seat $code $o 8 (of_decide_eq_true rfl) (by decide) (by decide)
       (fun _ => Scan.read_eight _ _ _) fun _ $seat $text => ?_
     have $seat := ($seat).forget fun _ mem => List.mem_cons_of_mem _ mem))

/-- The opcode builds one of the three errors. -/
theorem raise (code : Linked p I start opText) {k : Nat × Nat}
    (place : k ∈ [(442, 474), (622, 654), (544, 588)])
    (h : InOp p H sp g depth I start first (checkSig + word k.1) (held q link sig key) cost s) :
    CheckedArrives p s (Raises p H sp g depth I start first (held q link sig key) cost
      (checkSig + word k.2)) := by
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    error_step h seat text ex code 1024
    error_step h seat text ex code 1032
    error_step h seat text ex code 1040
    rv_window text ex
    simp only [h.stack]
    exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, seat⟩,
      by change _ + _ = _; decide, by change _ + _ = _; decide, rfl⟩

/-- The opcode has returned an error to its caller. -/
def Fails (sp g link : Word) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + word 1056 ∧ t.regs 27 = g ∧ t.regs 10 ≠ 0

/-- The error of the budget leaves the opcode. -/
theorem leaveBudget (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 474) (held q link sig key) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  rw [h.stack]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩,
    trivial⟩

/-- The errors of the key leave the opcode. -/
theorem leaveKey (code : Linked p I start opText) {k : Nat} (place : k ∈ [588, 654])
    (h : InOp p H sp g depth I start first (checkSig + word k) (held q link sig key) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · dsimp only [word]
    rv_window text ex
    rw [h.stack]
    refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
      h.get (by decide), ?_⟩
    rv_window text ex
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩,
    trivial⟩
  · dsimp only [word]
    rv_window text ex
    rw [h.stack]
    refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
      h.get (by decide), ?_⟩
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩,
    trivial⟩

end BtcLean.Impl.ISA.RV64.OpTapscript
