import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.RecordLoops
import BtcLean.Impl.ISA.RV64.SigAddFrame
import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.TapscriptCheck

/-!
  # The rules before the signature check of btcd's CHECKSIGADD on RV64

  After the last pop the opcode saves the signature slice. It charges a signature
  that is not empty to the budget of the input and then looks at the length of
  the key. These are the same rules as for OP_CHECKSIG in tapscript.

  Checked claims:
  * The opcode lowers the budget by 50 and fails if it was smaller.
  * The opcode refuses an empty key, and a key of unknown length only under the
    policy flag.
  * Every error returns to the caller of the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.OpTapscript (Operands Loaded)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link num x : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Operands}
  {sig key : List UInt8} {w : BitVec 32}

/-- The opcode saves the signature. An empty signature is not charged. -/
theorem save (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 112) (popped q link num key) cost s)
    (slice : s.regs 10 = q.sig ∧ s.regs 11 = word sig.length ∧ s.regs 12 = q.sigCap)
    (fine : s.regs 13 = 0) (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first (if sig = [] then sigAdd + 234 else sigAdd + 126)
        (held q link num sig key) cost u ∧
      (u.regs 10 = q.sig ∧ u.regs 11 = word sig.length ∧ u.regs 12 = q.sigCap) ∧
      (sig = [] → u.regs 16 = q.vm) := by
  obtain ⟨a0, a1, a2⟩ := slice
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [fine]
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, a2]
  refine Taproot.put seat code 368 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack, a0]
  refine Taproot.put seat code 392 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack, a1]
  refine Taproot.put seat code 352 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m seat text => ?_
  rv_window text ex
  simp only [a1, beq_iff_eq, empty_word short]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    have engine : readLE m (sp + 1056) 8 = q.vm := seat.holds (1056, 8, q.vm) (by simp)
    rv_until text ex 234
    simp only [h.stack, engine]
    exact ⟨seat.frame.get (o := word 1056) (n := 8) (of_decide_eq_true rfl), _, .refl,
      ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2⟩, fun _ => rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2⟩,
    fun no => absurd no nil⟩

/-- A signature lowers the budget. -/
theorem tally (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 126) (held q link num sig key) cost s)
    (slice : s.regs 10 = q.sig ∧ s.regs 11 = word sig.length ∧ s.regs 12 = q.sigCap)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (lined : q.vm.toNat % 8 = 0)
    (line : x.toNat % 8 = 0) (budget : Budget p H ⟨sp, depth, 1064⟩ I first x w) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start (tallied first x (w - 50))
        (if w.toInt < 50 then sigAdd + 162 else sigAdd + 234) (held q link num sig key) cost u ∧
        (50 ≤ w.toInt → Loaded q sig u.regs) := by
  obtain ⟨a0, a1, a2⟩ := slice
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have next := budget.charge (w - 50) seat
  replace budget := budget.now seat (by change ∀ r ∈ addArea, r.1 + r.2 ≤ 1064; decide)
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
  have place : (q.vm + 424).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (q.vm.toNat + 424) % 2 ^ 64 % 8 = 0
    omega
  have vm : readLE s.mem (sp + 1056) 8 = q.vm := seat.holds (1056, 8, q.vm) (by simp)
  have context : readLE s.mem (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  rv_window text ex
  simp only [h.stack, vm, context, budget.value]
  refine ⟨h.get (by decide), ⟨place, engine.place.mono fun _ h => h.1⟩, ⟨small, budget.read⟩,
    ⟨small, budget.write⟩, ?_⟩
  rw [store_low (v := (w - 50).zeroExtend 64) (by bv_decide)]
  replace text := code.now next.frame
  dsimp only at text
  change CheckedArrives p ⟨_, _, tallied s.mem x (w - 50)⟩ _
  rv_window text ex
  simp only [decide_eq_true_eq, sign]
  by_cases few : w.toInt < 50
  · rw [ite_eq_left few, ite_eq_left few]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, next⟩,
      fun no => absurd few (by omega)⟩
  rw [ite_eq_right few, ite_eq_right few]
  rv_window text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, next⟩, fun _ => ⟨a0, a1, a2, rfl⟩⟩

/-- The next place after the rules for the key. -/
def ruled (discourage : Bool) (key : List UInt8) : Word :=
  if key = [] then sigAdd + 342
  else if key.length ≠ 32 ∧ discourage then sigAdd + 266 else sigAdd + 334

/-- The opcode applies the rules for the key. -/
theorem rules (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 234) (held q link num sig key) cost s)
    (loaded : Loaded q sig s.regs) (flags : Span (fun x => p.readable x ∧ I x) q.vm 4)
    (line : q.vm.toNat % 8 = 0) (short : key.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first (ruled (discourages start q.vm) key)
        (held q link num sig key) cost u ∧ Loaded q sig u.regs ∧ u.regs 5 = word key.length := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 360) 8 = word key.length :=
    seat.holds (360, 8, word key.length) (by simp)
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
theorem choose (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 334) (held q link num sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length)
    (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first (if sig = [] then sigAdd + 836 else sigAdd + 402)
        (held q link num sig key) cost u ∧ Loaded q sig u.regs ∧ u.regs 5 = word key.length := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rv_window text ex
  rv_window text ex
  simp only [a1, beq_iff_eq, empty_word short]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, five⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨a0, a1, a2, a6⟩, five⟩

/-- The opcode builds one of the three errors. -/
theorem raise (code : Linked p I start addText) {k : Nat × Nat}
    (place : k ∈ [(162, 192), (266, 308), (342, 372)])
    (h : InAdd p H sp g depth I start first (sigAdd + word k.1) (held q link num sig key) cost s) :
    CheckedArrives p s (Raises 1064 addArea p H sp g depth I start first (held q link num sig key)
      cost 992 (sigAdd + word k.2)) := by
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    rv_error_step h seat text ex code 992
    rv_error_step h seat text ex code 1000
    rv_error_step h seat text ex code 1008
    rv_window text ex
    simp only [h.stack]
    exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, seat⟩,
      by change _ + _ = _; decide, by change _ + _ = _; decide, rfl⟩

/-- The errors before the signature check leave the opcode. -/
theorem leave (code : Linked p I start addText) {k : Nat} (place : k ∈ [192, 308, 372])
    (h : InAdd p H sp g depth I start first (sigAdd + word k) (held q link num sig key) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails 1016 sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl
  · dsimp only [word]
    rv_window text ex
    rw [h.stack]
    refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩, trivial⟩
  · dsimp only [word]
    rv_window text ex
    rw [h.stack]
    refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
      h.get (by decide), ?_⟩
    rv_window text ex
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩, trivial⟩
  dsimp only [word]
  rv_window text ex
  rw [h.stack]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
    h.get (by decide), ?_⟩
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.SigAdd
