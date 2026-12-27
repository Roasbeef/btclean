import BtcLean.Impl.ISA.RV64.Parse.HashItem
import BtcLean.Impl.ISA.RV64.Parse.ItemBatch

/-!
  # The hash of one witness stack in Core on RV64

  Checked claims:
  * `Hashing.fits`: what is left of the message is no longer than the message.
  * `elems_length`: a list is no longer than its encoding.
  * `hashItems`: the loop over the items.
  * `hashStack`: the number of items, the items, and the step to the next input.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h b c last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left more : List UInt8} {x : CountedList UInt8}
  {xs : List (CountedList UInt8)} {i n : Nat}

/-- What is left of the message is no longer than the message. -/
theorem Hashing.fits (s : Hashing p lib cell h r m message left heap) :
    left.length ≤ message.length := by
  obtain ⟨done, all, _⟩ := s.prior
  rw [← all, List.length_append]
  omega

/-- A list is no longer than its encoding. -/
theorem elems_length [Codec α] (one : ∀ x : α, 0 < (Codec.encode x).length) (xs : List α) :
    xs.length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := one x
    rw [encodeElems, List.length_append, List.length_cons]
    omega

/-- A length takes at least one byte. -/
theorem size_length (v : UInt64) : 0 < (CompactSize.encode v).length := by
  unfold CompactSize.encode
  split_ifs <;> simp

/-- An item takes at least one byte. -/
theorem item_length (x : CountedList UInt8) :
    0 < (Codec.encode x).length ∧ x.val.length ≤ (Codec.encode x).length := by
  have := size_length (UInt64.ofNat x.val.length)
  rw [encode_code, List.length_append]
  omega

/-- The loop over the items. -/
theorem hashItems (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (encodeElems (x :: xs) ++ left) heap)
    (rows : Rows p (ItemAt p) 24 b ((x :: xs).map Subtype.val) heap)
    (room : b.toNat + 24 * (x :: xs).length < 2 ^ 63)
    (end_ : last = b + BitVec.ofNat 64 (24 * (x :: xs).length))
    (regs : HashStackRegs r cell i u) (u8 : u 8 = b) (u18 : u 18 = last) :
    Leads p lib ⟨coreRV64HashTxBase + 414#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 448#64 ∧ HashStackRegs r cell i t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem := by
  have fits := s.fits
  rw [encodeElems, List.append_assoc, List.length_append] at fits
  have few : x.val.length < 2 ^ 32 := by
    have := (item_length x).2
    omega
  have short' : message.length < 2 ^ 63 := by omega
  induction xs generalizing x b u heap with
  | nil =>
    refine (hashItem (left := left) sink short' few (by simpa [encodeElems] using s) rows.1
      regs u8 u18).mono fun t done => ?_
    obtain ⟨at_, regs, _, _, s, frozen⟩ := done
    rw [ite_eq_left (show last = b + 24#64 from end_)] at at_
    exact ⟨at_, regs, s, frozen⟩
  | cons y xs ih =>
    rw [encodeElems, List.append_assoc] at s
    refine (hashItem (left := encodeElems (y :: xs) ++ left) sink short' few s rows.1 regs
      u8 u18).bind fun t done => ?_
    obtain ⟨pc, u1, m1⟩ := t
    obtain ⟨at_, regs, w8, w18, s, frozen⟩ := done
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at at_
    dsimp only at at_ regs w8 w18 s frozen
    subst at_
    have fits := s.fits
    rw [encodeElems, List.append_assoc, List.length_append] at fits
    refine (ih s (rows.2.frozen frozen) (next_room room) (end_.trans ?_) regs w8 w18 fits ?_).mono
      fun t ⟨at_, regs, s, more⟩ => ⟨at_, regs, s, frozen.trans more⟩
    · rw [BitVec.add_assoc]
      exact next_rows
    · have := (item_length y).2
      omega

/-- The function has hashed the witness stack with the number `i` and goes on with the
next one. -/
def StackHashed (p : Permissions) (lib : Library) (cell h : Word) (r : Nat → Word) (m : Memory)
    (message left : List UInt8) (i n : Nat) (c : Word) (heap : Memory) (t : State) : Prop :=
  t.pc = (if i + 1 < n then coreRV64HashTxBase + 378#64 else coreRV64HashTxBase + 476#64) ∧
  HashStackRegs r cell (i + 1) t.regs ∧ t.regs 18 = c ∧
  Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem

set_option maxRecDepth 65536 in
/-- The step to the next input. -/
theorem nextStack (less : i < n) (small : c.toNat + 104 * n < 2 ^ 63)
    (s : Hashing p lib cell h r m message left heap)
    (given : Given p 8 (r 10, 24)) (first : readLE heap (r 10) 8 = c)
    (second : readLE heap (r 10 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n))
    (regs : HashStackRegs r cell i u) :
    Leads p lib ⟨coreRV64HashTxBase + 448#64, u, heap⟩
      (StackHashed p lib cell h r m message left i n c heap) := by
  have ⟨shown, fixed⟩ := given
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := s.env.code .hashTx
  rv_run code' 378 476
  rw [add_sub_cancel_word, input_count (by omega), toNat_small (by omega : n < 2 ^ 64),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega : i + 1 < 2 ^ 64)]
  refine .done ⟨rfl, ?_, ?_, s, fun _ _ => rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  · dsimp only
    rv_fact

set_option maxRecDepth 65536 in
/-- The number of items. -/
theorem hashStackSize {wit : WitnessStack} (sink : HashSink p r (r 11) h 4320 m)
    (short : message.length < 2 ^ 63) (few : wit.val.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message
      (CompactSize.encode (UInt64.ofNat wit.val.length) ++ left) heap)
    (given : Given p 8 (c + BitVec.ofNat 64 (104 * i) + 80#64, 24))
    (start : readLE heap (c + BitVec.ofNat 64 (104 * i) + 80#64) 8 = b)
    (stop : readLE heap (c + BitVec.ofNat 64 (104 * i) + 88#64) 8 =
      b + BitVec.ofNat 64 (24 * wit.val.length)) (room : 24 * wit.val.length < 2 ^ 63)
    (regs : HashStackRegs r cell i u) (u18 : u 18 = c) :
    Leads p lib ⟨coreRV64HashTxBase + 378#64, u, heap⟩ fun t =>
      t.pc = (if b = b + BitVec.ofNat 64 (24 * wit.val.length) then coreRV64HashTxBase + 448#64
        else coreRV64HashTxBase + 414#64) ∧ HashStackRegs r cell i t.regs ∧ t.regs 8 = b ∧
      t.regs 18 = b + BitVec.ofNat 64 (24 * wit.val.length) ∧
      Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := s.env.code .hashTx
  have count := item_count room
  generalize offset : BitVec.ofNat 64 (104 * i) = o at u21 given start stop
  generalize BitVec.ofNat 64 (24 * wit.val.length) = z at stop count
  have ⟨shown, fixed⟩ := given
  rv_run code' 414 448
  rw [add_sub_cancel_word, count]
  refine (Hashing.compact sink short s (by rv_fact; decide) (by rv_fact) (by rv_fact) (by rv_fact)
    few).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 402#64 := at_.trans (by simp only [↓readPut]; rfl)
  have start : readLE m1 (c + o + 80#64) 8 = b := (given.first frozen 8 (by decide)).trans start
  have stop : readLE m1 (c + o + 80#64 + 8#64) 8 = b + z :=
    (given.field frozen 8 8 (by decide)).trans (by rwa [BitVec.add_assoc])
  have w18 : w 18 = c + o := by rv_fact
  have w21 : w 21 = o := by rv_fact
  have regs : HashStackRegs r cell i w := by
    refine ⟨?_, ?_, ?_, ?_, w21.trans offset.symm, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  have code' := s.env.code .hashTx
  clear held
  rv_run code' 414 448
  refine .done ⟨rfl, ?_, ?_, ?_, s, frozen⟩
  · have ⟨u2, u9, u19, u20, _, u22, u23, u24, kept⟩ := regs
    refine ⟨?_, ?_, ?_, ?_, Eq.trans ?_ offset.symm, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  all_goals dsimp only; rv_fact

/-- One witness stack. -/
theorem hashStack {wit : WitnessStack} (sink : HashSink p r (r 11) h 4320 m)
    (short : message.length < 2 ^ 32) (less : i < n) (small : c.toNat + 104 * n < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode wit ++ left) heap)
    (row : StackAt p (c + BitVec.ofNat 64 (104 * i) + 80#64) (wit.val.map Subtype.val) heap)
    (given : Given p 8 (r 10, 24)) (first : readLE heap (r 10) 8 = c)
    (second : readLE heap (r 10 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n))
    (regs : HashStackRegs r cell i u) (u18 : u 18 = c) :
    Leads p lib ⟨coreRV64HashTxBase + 378#64, u, heap⟩
      (StackHashed p lib cell h r m message left i n c heap) := by
  have short' : message.length < 2 ^ 63 := by omega
  rw [show Codec.encode wit = CompactSize.encode (UInt64.ofNat wit.val.length) ++
    encodeElems wit.val from rfl, List.append_assoc] at s
  have few : wit.val.length < 2 ^ 32 := by
    have fits := s.fits
    have := elems_length (fun x => (item_length x).1) wit.val
    simp only [List.length_append] at fits
    omega
  obtain ⟨header, b, start, stop, room, rows⟩ := row
  rw [List.length_map] at stop room
  rw [BitVec.add_assoc _ 80#64] at stop
  refine (hashStackSize sink short' few s header start stop (by omega) regs u18).bind
    fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, regs, w8, w18, s, frozen⟩ := done
  dsimp only at at_ regs w8 w18 s frozen
  have first := (given.first frozen 8 (by decide)).trans first
  have second := (given.field frozen 8 8 (by decide)).trans second
  have rows := rows.frozen frozen
  cases found : wit.val with
  | nil =>
    rw [found] at s at_
    rw [ite_eq_left (by simp)] at at_
    subst at_
    exact (nextStack less small s given first second regs).mono
      fun t ⟨at_, regs, w18, s, more⟩ => ⟨at_, regs, w18, s, frozen.trans more⟩
  | cons x xs =>
    rw [found] at s rows room at_ w18
    rw [ite_eq_right fun eq => some_rows (by decide) room eq.symm] at at_
    subst at_
    refine (hashItems sink short s rows room rfl regs w8 w18).bind fun t done => ?_
    obtain ⟨pc, w, m2⟩ := t
    obtain ⟨at_, regs, s, keep⟩ := done
    dsimp only at at_ regs s keep
    subst at_
    exact (nextStack less small s given ((given.first keep 8 (by decide)).trans first)
      ((given.field keep 8 8 (by decide)).trans second) regs).mono
      fun t ⟨at_, regs, w18, s, more⟩ =>
        ⟨at_, regs, w18, s, frozen.trans (keep.trans more)⟩

end BtcLean.Impl.ISA.RV64.Parse
