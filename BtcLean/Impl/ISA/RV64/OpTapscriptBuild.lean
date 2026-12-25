import BtcLean.Impl.ISA.RV64.OpTapscriptRules

/-!
  # btcd's CHECKSIG opcode builds a tapscript verifier on RV64

  The opcode clears a second record and calls newBaseTapscriptSigVerifier, which
  writes its result to the opcode's frame. The opcode then copies this result
  twice. The last copy is the receiver of the verify method.

  Checked claims:
  * The constructor gets the key, the signature and the engine of the opcode.
  * The last copy holds the 36 words of the result.
  * An error of the constructor is the error of the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link e : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first m0 : Memory} {s : State} {q : Operands} {l : Fields}
  {sig key : List UInt8} {area : List (Nat × Nat)} {r : Nat → Word}

/-- The state of the loop that clears the second record, after `n` rounds. -/
abbrev Wiping (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig key : List UInt8) (cost : Nat)
    (r : Nat → Word) : Nat → State → Prop :=
  Filling 1104 opArea p H sp g depth I start first (held q link sig key) cost r 736 (checkSig + 842)
    (checkSig + 882)

/-- The opcode starts the loop that clears the second record. -/
theorem prepare (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 834) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length) :
    CheckedArrives p s fun u => (Loaded q sig u.regs ∧ u.regs 5 = word key.length) ∧
      Wiping p H sp g depth I start first q link sig key cost u.regs 0 u := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 842
  simp only [h.stack]
  exact ⟨_, .refl, ⟨⟨a0, a1, a2, a6⟩, five⟩, ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩,
    fun _ _ => rfl, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- One round of the loop. -/
theorem wipe (code : Linked p I start opText) (small : n < 4)
    (h : Wiping p H sp g depth I start first q link sig key cost r n s) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link sig key cost r (n + 1)) := by
  interval_cases n
  · rv_fill_round h code 736 744 752 760 768 776 784 792
    loop_on
  · rv_fill_round h code 800 808 816 824 832 840 848 856
    loop_on
  · rv_fill_round h code 864 872 880 888 896 904 912 920
    loop_on
  rv_fill_round h code 928 936 944 952 960 968 976 984
  loop_out

/-- The opcode calls the constructor. -/
theorem construct (code : Linked p I start opText)
    (h : Wiping p H sp g depth I start first q link sig key cost r 4 s) (loaded : Loaded q sig r)
    (five : r 5 = word key.length) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first maker (held q link sig key) cost u ∧
        u.regs 1 = checkSig + 914 ∧ Passes q key sig u.regs := by
  obtain ⟨ready, keep, at_, -⟩ := h
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  refine from_pc (ready.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  rv_clear_step seat text ex code at_ 992
  rv_clear_step seat text ex code at_ 1000
  rv_clear_step seat text ex code at_ 1008
  rv_clear_step seat text ex code at_ 1016
  rename_i m _
  have k1 : readLE m (sp + 424) 8 = q.key := seat.holds (424, 8, q.key) (by simp)
  have k2 : readLE m (sp + 400) 8 = q.keyCap := seat.holds (400, 8, q.keyCap) (by simp)
  rv_window text ex
  simp only [ready.stack, k1, k2]
  exact ⟨ready.get (by decide), ready.get (by decide), _, .refl,
    ⟨by change _ + _ = _; decide, ready.stack, ready.thread, seat⟩, by change _ + _ = _; decide,
    rfl, (keep 5 (by decide)).trans five, rfl, (keep 10 (by decide)).trans a0,
    (keep 11 (by decide)).trans a1, (keep 12 (by decide)).trans a2, (keep 16 (by decide)).trans a6⟩

/-- The parts of the frame that hold the two copies. -/
def copies : List (Nat × Nat) := [(432, 288), (736, 288)]

/-- The loop of the first copy, after `n` rounds. The constructor returned the
error `e`. -/
abbrev First (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig : List UInt8) (e : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1104 copies p H sp g depth I start first (kept q link sig) e 8 736 m0 (checkSig + 924)
    (checkSig + 1000)

/-- The loop of the second copy, after `n` rounds. -/
abbrev Second (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig : List UInt8) (e : Word)
    (m0 : Memory) : Nat → State → Prop :=
  Moving 1104 copies p H sp g depth I start first (kept q link sig) e 736 432 m0 (checkSig + 1042)
    (checkSig + 1118)

/-- After the constructor the opcode starts the first copy of its result. -/
theorem copyStart (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 914) (kept q link sig) cost s) :
    CheckedArrives p s
      (First p H sp g depth I start s.mem q link sig (s.regs 10) s.mem 0) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_until text ex 924
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.frame, .refl, seat.holds,
    seat.inside, seat.cached⟩, .zero, rfl, rfl, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- One round of the first copy. -/
theorem copyFirst (code : Linked p I start opText) (small : n < 4)
    (h : First p H sp g depth I start first q link sig e m0 n s) :
    CheckedArrives p s
      (First p H sp g depth I start first q link sig e m0 (n + 1)) := by
  interval_cases n
  · rv_move_round h code 0 1 2 3 4 5 6 7
    loop_on
  · rv_move_round h code 8 9 10 11 12 13 14 15
    loop_on
  · rv_move_round h code 16 17 18 19 20 21 22 23
    loop_on
  rv_move_round h code 24 25 26 27 28 29 30 31
  loop_out

/-- One round of the second copy. -/
theorem copySecond (code : Linked p I start opText) (small : n < 4)
    (h : Second p H sp g depth I start first q link sig e m0 n s) :
    CheckedArrives p s
      (Second p H sp g depth I start first q link sig e m0 (n + 1)) := by
  interval_cases n
  · rv_move_round h code 0 1 2 3 4 5 6 7
    loop_on
  · rv_move_round h code 8 9 10 11 12 13 14 15
    loop_on
  · rv_move_round h code 16 17 18 19 20 21 22 23
    loop_on
  rv_move_round h code 24 25 26 27 28 29 30 31
  loop_out

/-- The end of the first copy starts the second one. -/
theorem copyNext (code : Linked p I start opText)
    (h : First p H sp g depth I start first q link sig e m0 4 s) :
    CheckedArrives p s fun u => Copied sp 8 736 m0 u.mem 36 ∧
      Second p H sp g depth I start first q link sig e u.mem 0 u := by
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  refine from_pc (ready.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  rv_move_step seat moved text ex code from_ at_ 32
  rv_move_step seat moved text ex code from_ at_ 33
  rv_move_step seat moved text ex code from_ at_ 34
  rv_move_step seat moved text ex code from_ at_ 35
  rv_until text ex 1042
  simp only [ready.stack]
  exact ⟨_, .refl, moved, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, .zero, err,
    rfl, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- After the second copy the opcode looks at the error. -/
theorem copyEnd (code : Linked p I start opText)
    (h : Second p H sp g depth I start first q link sig e m0 4 s) :
    CheckedArrives p s fun u => Copied sp 736 432 m0 u.mem 36 ∧
      ReadyIn 1104 copies p H sp g depth I start first
        (if e = 0 then checkSig + 1154 else checkSig + 1168) (kept q link sig) 0 u ∧
      u.regs 10 = e := by
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  refine from_pc (ready.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  rv_move_step seat moved text ex code from_ at_ 32
  rv_move_step seat moved text ex code from_ at_ 33
  rv_move_step seat moved text ex code from_ at_ 34
  rv_move_step seat moved text ex code from_ at_ 35
  rv_window text ex
  simp only [err]
  by_cases fine : e = 0
  · rw [ite_eq_right (by simpa using fine), ite_eq_left fine]
    exact ⟨_, .refl, moved, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, err⟩
  rw [ite_eq_left (by simpa using fine), ite_eq_right fine]
  exact ⟨_, .refl, moved, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, err⟩

/-- The error of the constructor leaves the opcode. -/
theorem giveUp (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 1168) (kept q link sig) cost s)
    (error : s.regs 10 ≠ 0) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails 1056 sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread, error⟩, trivial⟩

/-- The opcode calls the verify method on the last copy. -/
theorem invoke (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 1154) (kept q link sig) cost s)
    (fine : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      ReadyIn 1104 area p H sp g depth I start first btcdRV64SigVerifierVerifyBase
        (kept q link sig) cost u ∧ u.regs 1 = checkSig + 2048 ∧ u.regs 10 = sp + word 432 ∧
        u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (by decide), h.get (by decide), ?_⟩
  rv_window text ex
  simp only [fine]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.OpTapscript
