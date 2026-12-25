import BtcLean.Impl.ISA.RV64.FrameCopy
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
  {sig key : List UInt8} {area : List (Nat × Nat)}

/-- The state of the loop that clears the second record, after `n` rounds. -/
def Wiping (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig key : List UInt8) (cost n : Nat)
    (s : State) : Prop :=
  InOp p H sp g depth I start first (if n = 4 then checkSig + 882 else checkSig + 842)
    (held q link sig key) cost s ∧ (Loaded q sig s.regs ∧ s.regs 5 = word key.length) ∧
    s.regs 6 = sp + word (736 + 64 * n) ∧ s.regs 7 = sp + word 992

/-- The opcode starts the loop that clears the second record. -/
theorem prepare (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 834) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link sig key cost 0) := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 842
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩,
    ⟨⟨a0, a1, a2, a6⟩, five⟩, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- One round of the loop clears 64 bytes, moves the address and compares it. -/
local macro "wipe_round " h:ident code:ident o0:num o1:num o2:num o3:num o4:num o5:num o6:num
    o7:num : tactic =>
  `(tactic|
    (obtain ⟨ready, ⟨⟨a0, a1, a2, a6⟩, five⟩, at_, last⟩ := $h
     refine from_pc (ready.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     clear_step seat text ex $code at_ $o0
     clear_step seat text ex $code at_ $o1
     clear_step seat text ex $code at_ $o2
     clear_step seat text ex $code at_ $o3
     clear_step seat text ex $code at_ $o4
     clear_step seat text ex $code at_ $o5
     clear_step seat text ex $code at_ $o6
     clear_step seat text ex $code at_ $o7
     rv_window text ex
     simp only [at_, last]
     refine ⟨_, .refl, ⟨?_, ready.stack, ready.thread, seat⟩, ⟨⟨a0, a1, a2, a6⟩, five⟩, by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], last⟩))

/-- One round of the loop. -/
theorem wipe (code : Linked p I start opText) (small : n < 4)
    (h : Wiping p H sp g depth I start first q link sig key cost n s) :
    CheckedArrives p s (Wiping p H sp g depth I start first q link sig key cost (n + 1)) := by
  interval_cases n
  · wipe_round h code 736 744 752 760 768 776 784 792
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · wipe_round h code 800 808 816 824 832 840 848 856
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · wipe_round h code 864 872 880 888 896 904 912 920
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  wipe_round h code 928 936 944 952 960 968 976 984
  dsimp only
  rw [ite_eq_right (by simp only [word]; bv_decide)]
  decide

/-- The registers hold the arguments of the constructor. -/
def Passes (q : Operands) (key sig : List UInt8) (r : Nat → Word) : Prop :=
  r 10 = q.key ∧ r 11 = word key.length ∧ r 12 = q.keyCap ∧ r 13 = q.sig ∧
    r 14 = word sig.length ∧ r 15 = q.sigCap ∧ r 16 = q.vm

/-- The opcode calls the constructor. -/
theorem construct (code : Linked p I start opText)
    (h : Wiping p H sp g depth I start first q link sig key cost 4 s) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first maker (held q link sig key) cost u ∧
        u.regs 1 = checkSig + 914 ∧ Passes q key sig u.regs := by
  obtain ⟨ready, ⟨⟨a0, a1, a2, a6⟩, five⟩, at_, last⟩ := h
  refine from_pc (ready.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  clear_step seat text ex code at_ 992
  clear_step seat text ex code at_ 1000
  clear_step seat text ex code at_ 1008
  clear_step seat text ex code at_ 1016
  rename_i m _
  have k1 : readLE m (sp + 424) 8 = q.key := seat.holds (424, 8, q.key) (by simp)
  have k2 : readLE m (sp + 400) 8 = q.keyCap := seat.holds (400, 8, q.keyCap) (by simp)
  rv_window text ex
  simp only [ready.stack, k1, k2]
  exact ⟨ready.get (by decide), ready.get (by decide), _, .refl,
    ⟨by change _ + _ = _; decide, ready.stack, ready.thread, seat⟩, by change _ + _ = _; decide,
    rfl, five, rfl, a0, a1, a2, a6⟩

/-- The parts of the frame that hold the two copies. -/
def copies : List (Nat × Nat) := [(432, 288), (736, 288)]

/-- A loop that copies a record is after `n` rounds. The constructor returned
the error `e`. -/
def Moving (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig : List UInt8) (e : Word)
    (src dst : Nat) (m0 : Memory) (loop done : Nat) (n : Nat) (s : State) : Prop :=
  ReadyIn 1104 copies p H sp g depth I start first (checkSig + word (if n = 4 then done else loop))
    (kept q link sig) 0 s ∧
    Copied sp src dst m0 s.mem (8 * n) ∧ s.regs 10 = e ∧
    s.regs 8 = sp + word (src + 64 * n) ∧ s.regs 7 = sp + word (dst + 64 * n) ∧
    s.regs 6 = sp + word (src + 256)

/-- After the constructor the opcode starts the first copy of its result. -/
theorem copyStart (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 914) (kept q link sig) cost s) :
    CheckedArrives p s
      (Moving p H sp g depth I start s.mem q link sig (s.regs 10) 8 736 s.mem 924 1000 0) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_until text ex 924
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.frame, .refl, seat.holds,
    seat.inside, seat.cached⟩, .zero, rfl, rfl, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- One load and store of a copy. -/
local macro "copy_step " seat:ident moved:ident text:ident ex:ident code:ident from_:ident
    at_:ident k:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [$from_:ident, $at_:ident]
     refine copyWord (k := $k) $seat $moved $code (of_decide_eq_true rfl) (by decide)
       (by decide) (by decide) (by decide) (by simp only [word]; try bv_decide)
       (by simp only [word]; try bv_decide) rfl fun _ $seat $moved $text => ?_))

/-- One round of a copy moves 64 bytes and both addresses, and compares. -/
local macro "copy_round " h:ident code:ident k0:num k1:num k2:num k3:num k4:num k5:num k6:num
    k7:num : tactic =>
  `(tactic|
    (obtain ⟨ready, moved, err, from_, at_, last⟩ := $h
     refine from_pc ready.pc ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     copy_step seat moved text ex $code from_ at_ $k0
     copy_step seat moved text ex $code from_ at_ $k1
     copy_step seat moved text ex $code from_ at_ $k2
     copy_step seat moved text ex $code from_ at_ $k3
     copy_step seat moved text ex $code from_ at_ $k4
     copy_step seat moved text ex $code from_ at_ $k5
     copy_step seat moved text ex $code from_ at_ $k6
     copy_step seat moved text ex $code from_ at_ $k7
     rv_window text ex
     simp only [from_, at_, last]
     refine ⟨_, .refl, ⟨?_, ready.stack, ready.thread, seat⟩, moved, err, by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], last⟩))

/-- One round of the first copy. -/
theorem copyFirst (code : Linked p I start opText) (small : n < 4)
    (h : Moving p H sp g depth I start first q link sig e 8 736 m0 924 1000 n s) :
    CheckedArrives p s
      (Moving p H sp g depth I start first q link sig e 8 736 m0 924 1000 (n + 1)) := by
  interval_cases n <;>
    change ReadyIn 1104 copies p H sp g depth I start first (checkSig + 924) _ 0 s ∧ _ at h
  · copy_round h code 0 1 2 3 4 5 6 7
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · copy_round h code 8 9 10 11 12 13 14 15
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · copy_round h code 16 17 18 19 20 21 22 23
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  copy_round h code 24 25 26 27 28 29 30 31
  dsimp only
  rw [ite_eq_right (by simp only [word]; bv_decide)]
  decide

/-- One round of the second copy. -/
theorem copySecond (code : Linked p I start opText) (small : n < 4)
    (h : Moving p H sp g depth I start first q link sig e 736 432 m0 1042 1118 n s) :
    CheckedArrives p s
      (Moving p H sp g depth I start first q link sig e 736 432 m0 1042 1118 (n + 1)) := by
  interval_cases n <;>
    change ReadyIn 1104 copies p H sp g depth I start first (checkSig + 1042) _ 0 s ∧ _ at h
  · copy_round h code 0 1 2 3 4 5 6 7
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · copy_round h code 8 9 10 11 12 13 14 15
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · copy_round h code 16 17 18 19 20 21 22 23
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  copy_round h code 24 25 26 27 28 29 30 31
  dsimp only
  rw [ite_eq_right (by simp only [word]; bv_decide)]
  decide

/-- The end of the first copy starts the second one. -/
theorem copyNext (code : Linked p I start opText)
    (h : Moving p H sp g depth I start first q link sig e 8 736 m0 924 1000 4 s) :
    CheckedArrives p s fun u => Copied sp 8 736 m0 u.mem 36 ∧
      Moving p H sp g depth I start first q link sig e 736 432 u.mem 1042 1118 0 u := by
  change ReadyIn 1104 copies p H sp g depth I start first (checkSig + 1000) _ 0 s ∧ _ at h
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  refine from_pc ready.pc ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  copy_step seat moved text ex code from_ at_ 32
  copy_step seat moved text ex code from_ at_ 33
  copy_step seat moved text ex code from_ at_ 34
  copy_step seat moved text ex code from_ at_ 35
  rv_until text ex 1042
  simp only [ready.stack]
  exact ⟨_, .refl, moved, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, .zero, err,
    rfl, rfl, by simp [Btcd.RiscV.put, word]⟩

/-- After the second copy the opcode looks at the error. -/
theorem copyEnd (code : Linked p I start opText)
    (h : Moving p H sp g depth I start first q link sig e 736 432 m0 1042 1118 4 s) :
    CheckedArrives p s fun u => Copied sp 736 432 m0 u.mem 36 ∧
      ReadyIn 1104 copies p H sp g depth I start first
        (if e = 0 then checkSig + 1154 else checkSig + 1168) (kept q link sig) 0 u ∧
      u.regs 10 = e := by
  change ReadyIn 1104 copies p H sp g depth I start first (checkSig + 1118) _ 0 s ∧ _ at h
  obtain ⟨ready, moved, err, from_, at_, -⟩ := h
  refine from_pc ready.pc ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  copy_step seat moved text ex code from_ at_ 32
  copy_step seat moved text ex code from_ at_ 33
  copy_step seat moved text ex code from_ at_ 34
  copy_step seat moved text ex code from_ at_ 35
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
    CheckedArrives p s fun t => Fails sp g link t ∧ t.mem = s.mem := by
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
