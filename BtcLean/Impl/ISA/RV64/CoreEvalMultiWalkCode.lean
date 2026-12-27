import BtcLean.Impl.ISA.RV64.CoreEvalMultiDropCode
import BtcLean.Impl.ISA.RV64.CoreKeyEncoding
import BtcLean.Impl.ISA.RV64.CoreSigEncoding

/-!
  # The walk through signatures and keys on RV64

  The loop from +10738 compares the current signature with the current key.
  The frame holds the distance of the signature from the end of the stack at
  +136 and the number of signatures left at +128. X25 is the negative
  distance of the key.

  Checked claims:
  * The steps before, between and after the three calls of one iteration.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {out last : Word} {E : EvalCall} {r : Nat → Word}
  {count a b d keys left total : Nat}

/-- The registers of the walk. The key is `b` headers below the end of the
stack. -/
def walkLive (E : EvalCall) (b : Nat) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (9, E.vec), (18, E.script), (19, E.err), (20, third),
    (21, E.version), (22, E.version), (23, word E.position), (24, E.closed), (25, -word b),
    (27, E.stop)]

/-- The registers of the walk one by one. -/
theorem walkLive_all (h : Regs (walkLive E b) r) : r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 9 = E.vec ∧ r 18 = E.script ∧ r 19 = E.err ∧ r 20 = third ∧ r 21 = E.version ∧
    r 22 = E.version ∧ r 23 = word E.position ∧ r 24 = E.closed ∧ r 25 = -word b ∧
    r 27 = E.stop := by
  simpa [Regs, walkLive] using h

/-- The walk keeps three constants in the frame. -/
def walkSpills (E : EvalCall) (keys : Nat) : List (Word × Nat × Word) :=
  [(144#64, 8, E.sp + 188#64), (152#64, 8, E.sp + 896#64), (160#64, 4, word (keys + 1))]

/-- The walk starts behind the last key. -/
theorem walkStart (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (dropLive E d d) r) (cells : Cells m E.sp (dropSpills E))
    (keysAt : readLE m (E.sp + 120#64) 8 = word keys) (few : keys ≤ 20) :
    CheckedArrives p ⟨evalEntry + 10714, r, m⟩ (fun t => t.pc = evalEntry + 10738 ∧
      Regs (walkLive E 2) t.regs ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      Changes (spots E.sp [(144, 8), (152, 8), (160, 4)]) m t.mem ∧
      Cells t.mem E.sp (walkSpills E keys)) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  simp only [Cells, dropSpills, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at cells
  obtain ⟨c144, c152, c160, c176⟩ := cells
  rw [show evalEntry + 10714 = Part.body.base + 326 by decide]
  have one := addSigned (n := keys) (k := 1) (by omega)
  rv_steps 3 linked ex room [r2, c144, c152, c160, c176, keysAt, one] 350
  refine ⟨_, .refl, by dsimp only; decide, ?_, by simp [put_apply], by simp [put_apply],
    by slot_changes, ?_⟩
  · have two : (18446744073709551614#64 : Word) = -word 2 := by decide
    simp [Regs, walkLive, put_apply, *]
  · simp only [Cells, walkSpills, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, by simp⟩ <;> rv_norm [r2, c144, c152, c160, c176, one,
      X86.Counts.low (show keys + 1 < 2 ^ 32 by omega)]

/-- The signature is checked first. -/
theorem walkHead (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (walkLive E b) r) (r14 : r 14 = out) (r15 : r 15 = word (24 * count))
    (sigAt : readLE m (E.sp + 136#64) 8 = word a)
    (flagsAt : readLE m (E.sp + 56#64) 8 = E.flags)
    (pos : 0 < a) (le : a ≤ count) (few : a < 64) (pos' : 0 < b) (le' : b ≤ count)
    (small : count ≤ 8000512) :
    CheckedArrives p ⟨evalEntry + 10738, r, m⟩ (fun t => Regs (walkLive E b) t.regs ∧
      t.regs 26 = out + word (24 * (count - a)) ∧ t.regs 8 = E.flags ∧ t.pc = sigRule ∧
      t.regs 1 = evalEntry + 10834 ∧ t.regs 10 = out + word (24 * (count - a)) ∧
      t.regs 11 = E.flags ∧ t.regs 12 = E.err ∧
      t.mem = storeLE 8 m (E.sp + 120#64) (out + word (24 * (count - b)))) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  rw [show evalEntry + 10738 = Part.body.base + 350 by decide]
  rv_steps 4 linked ex room [r2, r14, r15, r19, r20, r25, sigAt, flagsAt,
    quotient (show count ≤ 10000000 by omega), negative few, fromEnd le, fromEnd' le',
    inRange pos le (by omega), inRange' pos' le' (by omega), headerOffset]
  refine ⟨_, .refl, ?_, ?_, by simp [put_apply], by dsimp only [sigRule]; decide,
    show Part.body.base + 446#64 = _ by decide, ?_, by simp [put_apply], by simp [put_apply], ?_⟩
  · simp [Regs, walkLive, put_apply, *]
  · simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact BitVec.add_comm _ _
  · simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact BitVec.add_comm _ _
  · dsimp only
    rw [BitVec.add_comm out]

/-- The key is checked next. -/
theorem walkKey {key : Word} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (walkLive E b) r) (r8 : r 8 = E.flags) (pass : r 10 = 1)
    (keyAt : readLE m (E.sp + 120#64) 8 = key)
    (kindAt : readLE m (E.sp + 144#64) 8 = E.sp + 188#64) :
    CheckedArrives p ⟨evalEntry + 10834, r, m⟩ (fun t => Regs (walkLive E b) t.regs ∧
      t.regs 26 = r 26 ∧ t.pc = keyRule ∧ t.regs 1 = evalEntry + 10850 ∧ t.regs 10 = key ∧
      t.regs 11 = E.flags ∧ t.regs 12 = E.sp + 188#64 ∧ t.regs 13 = E.err ∧ t.mem = m) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  rw [show evalEntry + 10834 = Part.body.base + 446 by decide]
  rv_steps 2 linked ex room [r2, r8, r19, pass, keyAt, kindAt, show (1#64 == 0#64) = false from rfl]
  refine ⟨_, .refl, ?_, by simp [put_apply], by dsimp only [keyRule]; decide,
    show Part.body.base + 462#64 = _ by decide, by simp [put_apply], by simp [put_apply],
    by simp [put_apply], by simp [put_apply], rfl⟩
  simp [Regs, walkLive, put_apply, *]

/-- A bad signature or a bad key ends the opcode. -/
theorem walkRefuse (linked : Linked p m) (fail : r 10 = 0) {o : Word}
    (at_ : o = 10834 ∨ o = 10850) :
    CheckedArrives p ⟨evalEntry + o, r, m⟩ (fun t => t.pc = evalEntry + 11146 ∧ t.mem = m ∧
      ∀ j, j ≠ 8 → t.regs j = r j) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rcases at_ with rfl | rfl
  · rw [show evalEntry + 10834 = Part.body.base + 446 by decide]
    rv_steps 1 linked ex linked [fail, show (0#64 == 0#64) = true from rfl]
    exact ⟨_, .refl, by dsimp only; decide, rfl, fun j _ => rfl⟩
  · rw [show evalEntry + 10850 = Part.body.base + 462 by decide]
    rv_steps 1 linked ex linked [fail, show (0#64 == 0#64) = true from rfl]
    exact ⟨_, .refl, by dsimp only; decide, rfl, fun j ne => by simp [put_apply, ne]⟩

/-- The checker object receives both elements and the script code. -/
theorem walkAsk {table target key : Word} (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : Regs (walkLive E b) r) (pass : r 10 = 1)
    (object : readLE m (E.sp + 88#64) 8 = E.checker) (first : readLE m E.checker 8 = table)
    (entry : readLE m table 8 = target) (read : DataAccess p.readable E.checker 8)
    (read2 : DataAccess p.readable table 8) (even : target.toNat % 2 = 0)
    (keyAt : readLE m (E.sp + 120#64) 8 = key)
    (codeAt : readLE m (E.sp + 152#64) 8 = E.sp + 896#64) :
    CheckedArrives p ⟨evalEntry + 10850, r, m⟩ (fun t => Regs (walkLive E b) t.regs ∧
      t.regs 26 = r 26 ∧ t.regs 8 = 1 ∧ t.pc = target ∧ t.regs 1 = evalEntry + 10872 ∧
      t.regs 10 = E.checker ∧ t.regs 11 = r 26 ∧ t.regs 12 = key ∧ t.regs 13 = E.sp + 896#64 ∧
      t.regs 14 = E.version ∧ t.mem = m) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  rw [show evalEntry + 10850 = Part.body.base + 462 by decide]
  rv_steps 2 linked ex room [r2, r21, pass, object, first, entry, keyAt, codeAt,
    show (1#64 == 0#64) = false from rfl]
  refine ⟨_, .refl, ?_, by simp [put_apply], by simp [put_apply], even_link even,
    show Part.body.base + 484#64 = _ by decide, by simp [put_apply], by simp [put_apply],
    by simp [put_apply], by simp [put_apply], by simp [put_apply], rfl⟩
  simp [Regs, walkLive, put_apply, *]

/-- The registers at the cleanup. X8 holds the answer of the walk, X25 the
number of operands. -/
def cleanLive (E : EvalCall) (n : Nat) (ok : Bool) (out last : Word) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, if ok then 1 else 0), (9, E.vec), (13, out),
    (18, E.script), (19, E.err), (20, third), (21, E.version), (22, E.version),
    (23, word E.position), (24, E.closed), (25, word n), (26, last), (27, E.stop)]

/-- The registers at the cleanup one by one. -/
theorem cleanLive_all {n : Nat} {ok : Bool} (h : Regs (cleanLive E n ok out last) r) :
    r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧ r 8 = (if ok then 1 else 0) ∧ r 9 = E.vec ∧
    r 13 = out ∧ r 18 = E.script ∧ r 19 = E.err ∧ r 20 = third ∧ r 21 = E.version ∧
    r 22 = E.version ∧ r 23 = word E.position ∧ r 24 = E.closed ∧ r 25 = word n ∧ r 26 = last ∧
    r 27 = E.stop := by
  simpa [Regs, cleanLive] using h

/-- One operand less, computed with a 32-bit instruction. -/
theorem fewer (pos : 0 < total) (small : total < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word total + 18446744073709551615#64)) =
      word (total - 1) := by
  rw [lessOne pos]
  exact X86.Counts.signed (by omega)

/-- The walk is over. The next loop drops the operands. -/
private theorem walkDone {ok : Bool} {b : Nat} (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : Regs (walkLive E b) r) (r13 : r 13 = out)
    (r26 : r 26 = last) (r8 : r 8 = if ok then 1 else 0)
    (totalAt : readLE m (E.sp + 184#64) 4 = word total) (few : total < 64) (some : 0 < total) :
    CheckedArrives p ⟨Part.clean.base + 2#64, r, m⟩ (fun t => t.pc = evalEntry + 11998 ∧
      t.mem = m ∧ Regs (cleanLive E (total - 1) ok out last) t.regs) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  rv_steps 1 linked ex room [r2, totalAt, X86.Counts.signed (n := total) (by omega),
    fewer some (by omega)] 8
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
  simp [Regs, cleanLive, put_apply, *]

/-- The test at the end of an iteration. -/
private theorem walkTest (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (walkLive E b) r) (r8 : r 8 = 1)
    (leftAt : readLE m (E.sp + 128#64) 8 = word left)
    (keysAt : readLE m (E.sp + 160#64) 4 = word (keys + 1))
    (totalAt : readLE m (E.sp + 184#64) 4 = word total) (small : total < 64) (some : 0 < total)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (end_ : readLE m (E.vec + 8#64) 8 = last)
    (few : keys ≤ 20) (less : left ≤ 20) (le : b ≤ keys + 1) :
    CheckedArrives p ⟨Part.body.base + 498#64, r, m⟩ (fun t => t.mem = m ∧
      if left = 0 ∨ keys + 1 - b < left then t.pc = evalEntry + 11998 ∧
        Regs (cleanLive E (total - 1) (decide (left = 0)) out last) t.regs
      else t.pc = evalEntry + 10738 ∧ Regs (walkLive E (b + 1)) t.regs ∧ t.regs 14 = out ∧
        t.regs 15 = last + -out) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  have a8 := field_access read even 8#64 8 (by decide) (by decide)
  have a0 := first_access read even 8 (by decide) (by decide)
  have rest : BitVec.signExtend 64 (BitVec.truncate 32 (word (keys + 1) + -word b)) =
      word (keys + 1 - b) := by
    rw [fromEnd' le]
    exact X86.Counts.signed (by omega)
  have test : ((word (keys + 1 - b)).toInt < (word left).toInt) = (keys + 1 - b < left) := by
    simpa using signedUnder (n := keys + 1 - b) (k := left) (by omega) (by omega)
  have none : (word left == 0#64) = decide (left = 0) := X86.Counts.same (by omega) (by decide)
  rv_steps 1 linked ex room [r2, r9, r25, leftAt, keysAt, first, end_, rest, test,
    X86.Counts.signed (n := keys + 1) (by omega), decide_eq_true_eq]
  by_cases over : keys + 1 - b < left
  · have pos : left ≠ 0 := by omega
    simp only [over, ↓reduceIte, or_true]
    refine enterPart .clean 0 full (by decide) fun code exT => ?_
    simp only [Part.image] at code exT
    rv_steps 1 code exT room [r2] 2
    refine joinPath (walkDone (ok := false) (b := b) full room (out := out) (last := last) ?_
      (by simp [put_apply]) (by simp [put_apply]) (by simp [put_apply]) totalAt small some) rfl ?_
    · simp [Regs, walkLive, put_apply, *]
    · rintro t ⟨pc, mem, live⟩
      exact ⟨mem, pc, by simpa [pos] using live⟩
  simp only [over, ↓reduceIte, or_false]
  rv_steps 1 linked ex room [r25, leftAt, none, nextEnd]
  by_cases zero : left = 0
  · simp only [zero, decide_true, ↓reduceIte]
    refine enterPart .clean 2 full (by decide) fun code exT => ?_
    clear code exT
    refine joinPath (walkDone (ok := true) (b := b + 1) full room (out := out) (last := last) ?_
      (by simp [put_apply]) (by simp [put_apply]) (by simp [put_apply, r8]) totalAt small some)
      rfl ?_
    · simp [Regs, walkLive, put_apply, *]
    · rintro t ⟨pc, mem, live⟩
      exact ⟨mem, pc, live⟩
  simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [] 350
  refine ⟨_, .refl, rfl, by dsimp only; decide, ?_, by simp [put_apply],
    by simp [put_apply, BitVec.sub_eq_add_neg]⟩
  simp [Regs, walkLive, put_apply, *]

/-- The slots that a match changes. -/
def walkSlots : List (Word × Nat) := [(128#64, 8), (136#64, 8)]

/-- After the answer the walk goes to the next key. It stops when no signature
is left or when more signatures than keys are left. -/
theorem walkNext {ok : Bool} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (walkLive E b) r) (r8 : r 8 = 1) (bit : r 10 = if ok then 1 else 0)
    (sigAt : readLE m (E.sp + 136#64) 8 = word a) (leftAt : readLE m (E.sp + 128#64) 8 = word left)
    (keysAt : readLE m (E.sp + 160#64) 4 = word (keys + 1))
    (totalAt : readLE m (E.sp + 184#64) 4 = word total) (small : total < 64) (some : 0 < total)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (end_ : readLE m (E.vec + 8#64) 8 = last)
    (apart : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 24)
    (few : keys ≤ 20) (pos : 0 < left) (less : left ≤ 20) (fits : a < 64) (le : b ≤ keys + 1) :
    CheckedArrives p ⟨evalEntry + 10872, r, m⟩ (fun t =>
      Changes (spots E.sp walkSlots) m t.mem ∧
      readLE t.mem (E.sp + 136#64) 8 = word (a + ok.toNat) ∧
      readLE t.mem (E.sp + 128#64) 8 = word (left - ok.toNat) ∧
      if left - ok.toNat = 0 ∨ keys + 1 - b < left - ok.toNat then t.pc = evalEntry + 11998 ∧
        Regs (cleanLive E (total - 1) (decide (left - ok.toNat = 0)) out last) t.regs
      else t.pc = evalEntry + 10738 ∧ Regs (walkLive E (b + 1)) t.regs ∧ t.regs 14 = out ∧
        t.regs 15 = last + -out) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := walkLive_all hold
  rw [show evalEntry + 10872 = Part.body.base + 484 by decide]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at bit
    rv_steps 1 linked ex room [bit, show (0#64 == 0#64) = true from rfl]
    refine joinPath (walkTest full room hold r8 leftAt keysAt totalAt small some read even first
      end_ few less le) rfl ?_
    rintro t ⟨mem, done⟩
    exact ⟨mem ▸ .refl, mem ▸ sigAt, mem ▸ leftAt, done⟩
  · simp only [↓reduceIte] at bit
    have v8 := apart.field 8 8 (by decide)
    have v0 : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 8 := by
      simpa using apart.field 0 8 (by decide)
    have more := addSigned (n := a) (k := 1) (by omega)
    have less1 := fewer pos (show left < 2 ^ 31 by omega)
    rv_steps 3 linked ex room [r2, bit, show (1#64 == 0#64) = false from rfl, sigAt, leftAt, more,
      less1] 498
    clear linked
    generalize hm : storeLE 8 _ (E.sp + 128#64) _ = m1
    have keep : Changes (spots E.sp walkSlots) m m1 := by
      rw [← hm]; unfold walkSlots; slot_changes
    have s1 : readLE m1 (E.sp + 136#64) 8 = word (a + 1) := by
      rw [← hm]; rv_norm [r2]
    have l1 : readLE m1 (E.sp + 128#64) 8 = word (left - 1) := by
      rw [← hm]; rv_norm [r2]
    clear hm
    have full := full.changes keep (room.spots (by decide))
    have inner := inFrame keep (by decide)
    have cell (o : Word) (n : Nat) (w : Word) (at_ : readLE m (E.sp + o) n = w)
        (gap : ∀ q ∈ walkSlots, ∀ i : Fin n, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
        readLE m1 (E.sp + o) n = w := (keep.read (StackBlock.clearSpot E.sp _ _ gap)).trans at_
    refine joinPath (walkTest (b := b) full room ?_ (by simp [put_apply, r8]) l1
      (cell _ _ _ keysAt (by decide)) (cell _ _ _ totalAt (by decide)) small some read even
      ((inner.read (.single v0)).trans first) ((inner.read (.single v8)).trans end_) few (by omega)
      le) rfl ?_
    · simp [Regs, walkLive, put_apply, *]
    rintro t ⟨mem, done⟩
    exact ⟨mem ▸ keep, mem ▸ s1, mem ▸ l1, done⟩

/-- Without signatures there is no walk. -/
theorem cleanEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) {end' : Word}
    (hold : Regs (bodyLive E end') r) (totalAt : readLE m (E.sp + 184#64) 4 = word total)
    (small : total < 64) (some : 0 < total) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (first : readLE m E.vec 8 = out)
    (end_ : readLE m (E.vec + 8#64) 8 = last) :
    CheckedArrives p ⟨evalEntry + 14734, r, m⟩ (fun t => t.pc = evalEntry + 11998 ∧
      t.mem = m ∧ Regs (cleanLive E (total - 1) true out last) t.regs) := by
  have ex := (linked_part linked .none).2
  replace linked := (linked_part linked .none).1
  simp only [Part.image] at linked ex
  obtain ⟨⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩, r8, r20, r26⟩ := bodyLive_all hold
  have a8 := field_access read even 8#64 8 (by decide) (by decide)
  have a0 := first_access read even 8 (by decide) (by decide)
  rw [show evalEntry + 14734 = Part.none.base + 0 by decide]
  rv_steps 1 linked ex room [r2, r9, totalAt, first, end_,
    X86.Counts.signed (n := total) (by omega), fewer some (by omega)]
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
  simp [Regs, cleanLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
