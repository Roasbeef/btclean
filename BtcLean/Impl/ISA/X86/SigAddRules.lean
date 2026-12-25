import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.TapscriptCheck
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.FrameBeside
import BtcLean.Impl.ISA.X86.SigAddFrame

/-!
  # The rules before the signature check of btcd's CHECKSIGADD on x86-64

  After the last pop the opcode saves the signature slice. It charges a signature
  that is not empty to the budget of the input and then looks at the length of
  the key. These are the same rules as for OP_CHECKSIG in tapscript.

  Checked claims:
  * The opcode lowers the budget by 50 and fails if it was smaller.
  * The opcode refuses an empty key, and a key of unknown length only under the
    policy flag.
  * Every error returns to the caller of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpTapscript (Loaded)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link num x : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : SigParse.Args}
  {sig key : List UInt8} {w : BitVec 32}

/-- The opcode saves the signature. An empty signature is not charged. -/
theorem save (user : Canonical p) (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 165) sp g) (popped q link num key)
      cost s) (slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap)
    (fine : s.regs 7 = 0) (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first
        (Runs (if sig = [] then sigAdd + 356 else sigAdd + 207) sp g) (held q link num sig key)
        cost u ∧
      (u.regs 0 = q.sig ∧ u.regs 3 = word sig.length ∧ u.regs 1 = q.sigCap) ∧
      (sig = [] → u.regs 9 = q.vm) := by
  obtain ⟨a0, a3, a1⟩ := slice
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
  simp only [zeroAdd, run.stack, a1]
  refine Taproot.put user seat code 360 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine Taproot.put user seat code 384 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine Taproot.put user seat code 344 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m seat text => ?_
  x86_block text
  simp only [a3, beq_iff_eq, empty_word short]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    have engine : readLE m (sp + 1056) 8 = q.vm := seat.holds (1056, 8, q.vm) (by simp)
    x86_block text 356
    simp only [zeroAdd, run.stack, engine]
    exact ⟨h.get user (q := 1056) (by decide), by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, ⟨a0, a3, a1⟩,
      fun _ => rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, ⟨a0, a3, a1⟩,
    fun no => absurd no nil⟩

/-- A signature lowers the budget. -/
theorem tally (user : Canonical p) (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 207) sp g) (held q link num sig key)
      cost s) (slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x)
    (budget : Budget p H ⟨sp, depth, 1064⟩ I first x w) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start (tallied first x (w - 50))
        (Runs (if w.toInt < 50 then sigAdd + 245 else sigAdd + 356) sp g)
        (held q link num sig key) cost u ∧ Loaded q sig u.regs := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have next := budget.charge (w - 50) seat
  replace budget := budget.now seat (by change ∀ r ∈ addArea, r.1 + r.2 ≤ 1064; decide)
  have sign : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (w - 50)) : BitVec 32).toInt < 0) =
      (w.toInt < 50) := by
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (w - 50)) = w - 50 by bv_decide,
      show (0 : Int) = (0 : BitVec 32).toInt from rfl, ← BitVec.slt_iff_toInt_lt, budget.spent,
      decide_eq_true_iff]
  have less : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 w)) + -50 : Word)) = (w - 50).zeroExtend 64 := by bv_decide
  have vm : readLE s.mem (sp + 1056) 8 = q.vm := seat.holds (1056, 8, q.vm) (by simp)
  have context : readLE s.mem (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  x86_block text
  simp only [zeroAdd, run.stack, vm, context, budget.value, less]
  refine ⟨h.get user (q := 1056) (by decide), user.read (engine.place.mono fun _ h => h.1),
    user.read budget.read, user.write budget.write, ?_⟩
  replace text := code.now next.frame
  dsimp only at text
  change CheckedArrives p ⟨_, _, _, tallied s.mem x (w - 50), _⟩ _
  x86_block text
  simp only [decide_eq_true_eq, sign]
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small, ite_eq_left small]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, next⟩, ⟨slice, rfl⟩⟩
  rw [ite_eq_right small, ite_eq_right small]
  x86_block text
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, next⟩, ⟨slice, rfl⟩⟩

/-- The next place after the rules for the key. -/
def ruled (discourage : Bool) (key : List UInt8) : Word :=
  if key = [] then sigAdd + 511
  else if key.length ≠ 32 ∧ discourage then sigAdd + 390 else sigAdd + 505

/-- The opcode applies the rules for the key. -/
theorem rules (user : Canonical p) (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 356) sp g) (held q link num sig key)
      cost s) (loaded : Loaded q sig s.regs) (flags : Span (fun x => p.readable x ∧ I x) q.vm 4)
    (short : key.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first (Runs (ruled (discourages start q.vm) key) sp g)
        (held q link num sig key) cost u ∧ Loaded q sig u.regs ∧ u.regs 2 = word key.length := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 352) 8 = word key.length :=
    seat.holds (352, 8, word key.length) (by simp)
  have bits : readLE s.mem (q.vm + 0) 4 = readLE start q.vm 4 :=
    (congrArg (readLE s.mem · 4) (addZero _)).trans (seat.frame.read (flags.mono fun _ h => h.2))
  have full : (word key.length = 32) = (key.length = 32) := by
    refine propext ⟨fun same => ?_, fun same => by rw [same]; rfl⟩
    have := congrArg BitVec.toNat same
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this
  unfold ruled
  x86_block text
  simp only [zeroAdd, run.stack, size, beq_iff_eq, empty_word short]
  refine ⟨h.get user (q := 352) (by decide), ?_⟩
  by_cases nil : key = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  x86_block text
  simp only [beq_iff_eq, full]
  by_cases known : key.length = 32
  · rw [ite_eq_left known, ite_eq_right (by simp [known])]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, rfl⟩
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
      ⟨loaded.slice, loaded.engine⟩, rfl⟩
  | false =>
    rw [ite_eq_left (by decide), ite_eq_right (by simp)]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, rfl⟩

/-- The key passed the rules. An empty signature needs no verifier. -/
theorem choose (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 505) sp g) (held q link num sig key)
      cost s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length)
    (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InAdd p H sp g depth I start first
        (Runs (if sig = [] then sigAdd + 1046 else sigAdd + 626) sp g) (held q link num sig key)
        cost u ∧ Loaded q sig u.regs ∧ u.regs 2 = word key.length := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  x86_block text
  x86_block text
  simp only [loaded.slice.2.1, beq_iff_eq, empty_word short]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨loaded.slice, loaded.engine⟩, two⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
    ⟨loaded.slice, loaded.engine⟩, two⟩

/-- The opcode builds an error without a description. The places are those of the
budget and of the empty key. -/
theorem raisePlain (user : Canonical p) (code : Linked p I start addText) {k : Nat × Nat}
    (place : k ∈ [(245, 286), (511, 552)]) (deep : 8 ≤ depth)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + word k.1) sp g)
      (held q link num sig key) cost s) :
    CheckedArrives p s (Raises 1064 addArea p H sp g depth I start first (held q link num sig key)
      cost 984 (sigAdd + word k.2)) := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    error_step user run seat text code 984
    x86_block text
    simp only [zeroAdd, run.stack]
    refine putPair user seat code 992 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
      .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The opcode builds the error for a key of an unknown length. -/
theorem raiseUnknown (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 390) sp g) (held q link num sig key)
      cost s) :
    CheckedArrives p s (Raises 1064 addArea p H sp g depth I start first (held q link num sig key)
      cost 984 (sigAdd + 453)) := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  error_step user run seat text code 984
  error_step user run seat text code 992
  error_step user run seat text code 1000
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The errors before the signature check leave the opcode. -/
theorem leave (user : Canonical p) (code : Linked p I start addText) {k : Nat}
    (place : k ∈ [286, 453, 552])
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + word k) sp g) (held q link num sig key)
      cost s) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Fails 1024 sp g link t ∧ t.mem = s.mem := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1016) 8 = link := seat.holds (1016, 8, link) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine ⟨h.get user (q := 360) (by decide), h.get user (q := 344) (by decide),
      h.get user (q := 1056) (by decide), h.get user (q := 384) (by decide), ?_⟩
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
      by change (_ + _ : Word) ≠ 0; decide⟩
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine ⟨h.get user (q := 360) (by decide), h.get user (q := 352) (by decide),
      h.get user (q := 344) (by decide), h.get user (q := 1056) (by decide),
      h.get user (q := 384) (by decide), ?_⟩
    x86_block text
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
      by change (_ + _ : Word) ≠ 0; decide⟩
  dsimp only [word]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user (q := 360) (by decide), h.get user (q := 352) (by decide),
    h.get user (q := 344) (by decide), h.get user (q := 1056) (by decide),
    h.get user (q := 384) (by decide), ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
      by change (_ + _ : Word) ≠ 0; decide⟩

end BtcLean.Impl.ISA.X86.SigAdd
