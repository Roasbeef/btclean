import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.Btcd.RiscV.TokenizerBarrier

/-!
  # Decoded blocks for the release tokenizer

  Each block starts at the current machine PC. Only the composition of
  the resulting traces and the field lemmas are shared with the original
  instruction proofs.

  Checked claims:
  * A live cursor selects the linked record for the byte it reads.
  * One-byte tokens return the Lean result with a disabled barrier or
    with space for the three pointer writes.
-/

namespace BtcLean.Impl.ISA.RV64.Tokenizer

open BtcLean.Impl.Btcd.RiscV hiding entry image
open BtcLean.Impl.Btcd.RiscV.Tokenizer hiding frame

set_option maxRecDepth 8192

private theorem advance : type_of% advances_ordinal_before_lookup := by
  intro r m mapped stack code object live
  dsimp only
  have saved : Text.Mapped entry image (store64 m (r 2 + (-168)) (r 1)) :=
    mapped.afterStore 8 (r 1) code
  have err := read_after_spill m (r 2 + (-168)) (r 10 + 72) (r 1) 8 (object.field 72 8 (by decide))
  have cursor := read_after_spill m (r 2 + (-168)) (r 10 + 28) (r 1) 4
    (object.field 28 4 (by decide))
  have len := read_after_spill m (r 2 + (-168)) (r 10 + 8) (r 1) 8 (object.field 8 8 (by decide))
  have ord := read_after_spill m (r 2 + (-168)) (r 10 + 32) (r 1) 4
    (object.field 32 4 (by decide))
  have ok : readLE m (r 10 + 72) 8 = 0 := by
    by_contra ne
    exact live (.inl ne)
  have more : signed32 (readLE m (r 10 + 28) 4) < signed32 (readLE m (r 10 + 8) 8) :=
    Int.lt_of_not_ge (fun h => live (.inr h))
  rv_block mapped
  rw [ite_eq_left (decide_eq_true stack)]
  rv_block mapped
  rv_block saved
  rw [store64_twice]
  rv_block saved
  rw [err, ite_eq_right (fun h => bne_iff_ne.mp h ok)]
  rv_block saved
  simp only [cursor, len, decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  unfold signed32 at more
  rw [ite_eq_left more]
  rv_block saved
  rw [ord]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, ?_⟩
  · rw [readLE_store32, successor_low]
  · intro i h2 h5 h6 h7
    simp [put_apply, h2, h5, h6, h7]

private theorem lookup : type_of% lookup_selects_width := by
  intro r m data bytes pos inRange fit mapped view slot table
  let op := bytes[pos]
  have pcRel : entry + (78#64 + (0x822000 + (-0x74e))) = tableSlot := by decide
  have cursor : ((readLE m (r 10 + 28) 4).truncate 32).signExtend 64 = BitVec.ofNat 64 pos := by
    have h : ((readLE m (r 10 + 28) 4).truncate 32).toInt = (pos : Int) := view.cursor
    rw [BitVec.signExtend, h, BitVec.ofInt_natCast]
  have bound : ¬(BitVec.ofNat 64 bytes.length).toNat ≤ (BitVec.ofNat 64 pos).toNat := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (lt_trans inRange fit)] using Nat.not_le.mpr inRange
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos inRange]
  rv_block mapped
  rw [pcRel, slot, cursor, view.size]
  simp only [decide_eq_true_eq]
  rw [ite_eq_right bound]
  rv_block mapped
  rw [view.basePtr, byte]
  have width : readLE m (OpcodeTable.base + op.toBitVec.zeroExtend 64 * 40 + 24) 8 =
      OpcodeTable.width op := (table op).trans (OpcodeTable.width_eq op)
  rw [BitVec.add_assoc] at width
  rw [width]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have eq : OpcodeTable.width op + (-1) = 0 ↔ OpcodeTable.width op = 1 := by
      rw [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add]
      rfl
    by_cases h : OpcodeTable.width op = 1
    · rw [ite_eq_left h, ite_eq_right (fun h' => (bne_iff_ne.mp h') (eq.mpr h))]
      rfl
    · rw [ite_eq_right h, ite_eq_left (bne_iff_ne.mpr (fun h' => h (eq.mp h')))]
      rfl
  · intro i h5 h6 h7 h8 h9 h12 h13
    simp [put_apply, h5, h6, h7, h8, h9, h12, h13]

private theorem choose : type_of% oneByte_barrier_choice := by
  intro r m mapped code flag
  dsimp only
  have next := mapped.afterStore 4 (r 6 + 1) (code.storeField 28 4 (by decide))
  have loadFlag : readLE (storeLE 4 m (r 10 + 28#64) (r 6 + 1)) barrierFlag 4 =
      readLE m barrierFlag 4 := (flag.storeField 28 4 (by decide)).read_store m (r 6 + 1)
  have addr : entry + (142#64 + (0x846000 + 0x5e2)) = barrierFlag := by decide
  rv_block mapped
  rv_block next
  rw [addr, loadFlag]
  by_cases disabled : readLE m barrierFlag 4 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr disabled)]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_left disabled]
    refine ⟨rfl, ?_⟩
    funext i
    by_cases h : i = 6 <;> simp [put, disabled, h]
  · rw [ite_eq_right (fun h => disabled (beq_iff_eq.mp h))]
    rv_block next
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_right disabled]
    refine ⟨rfl, ?_⟩
    funext i
    by_cases h : i = 6 <;> simp [barrierArgs, advanceCursor, put, h]

private theorem fill : type_of% oneByte_fills_barrier := by
  intro r m mapped code
  dsimp only
  have field := code.storeField 0 8 (by decide)
  rw [show r 24 + BitVec.ofNat 64 0 = r 24 from BitVec.add_zero _] at field
  have m1 := mapped.afterStore 8 (r 5) field
  have m2 := m1.afterStore 8 (r 6) (code.storeField 8 8 (by decide))
  rv_block mapped
  rv_block m1
  rv_block m2
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem publish : type_of% oneByte_epilogue := by
  intro r m mapped code stack ra saved aligned
  have m1 := mapped.afterStore 8 (r 5) (code.storeField 40 8 (by decide))
  have m2 := m1.afterStore 8 0 (code.storeField 56 8 (by decide))
  have m3 := m2.afterStore 8 0 (code.storeField 64 8 (by decide))
  have m4 := m3.afterStore 8 0 (code.storeField 48 8 (by decide))
  have ret : readLE (publishOne m (r 10) (r 5)) (r 2) 8 = ra := by
    exact ((stack.storeField 48 8 (by decide)).read_store _ _).trans
      (((stack.storeField 64 8 (by decide)).read_store _ _).trans
      (((stack.storeField 56 8 (by decide)).read_store _ _).trans
      (((stack.storeField 40 8 (by decide)).read_store _ _).trans saved)))
  rv_block mapped
  rv_block m1
  rv_block m2
  rv_block m3
  rv_block m4
  change readLE (publishOne m (r 10) (r 5)) (r 2) 8 &&& ~~~1 = ra ∧ _ ∧
    put (put (put r 10 1) 1 (readLE (publishOne m (r 10) (r 5)) (r 2) 8)) 2 (r 2 + 168) = _
  rw [ret, aligned]
  exact ⟨rfl, rfl, rfl⟩

section Runtime

open BtcLean.Impl.Btcd.RiscV.WriteBarrier

private theorem enter : type_of% enters_reservation := by
  intro r m tramp three
  rv_block tramp
  change Arrives ⟨Three.entry, _, m⟩ _
  rv_block three
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem capacity : type_of% reaches_capacity := by
  intro r m machine p start limit mapped textSafe g gSafe proc procSafe next nextSafe
    ending endSafe request
  suffices arrived : Arrives ⟨Reserve.entry, r, m⟩ (fun t =>
      t = ⟨Reserve.entry + 38, capacityRegs r p start limit, saved r m⟩) by
    obtain ⟨_, path, rfl⟩ := arrived
    exact path
  have m1 := mapped.afterStore 8 (r 1) (saveBase textSafe)
  have m2 := m1.afterStore 8 (r 10) (textSafe.storeField 192 8 (by decide))
  have m3 : Text.Mapped Reserve.entry Reserve.image (saved r m) :=
    m2.afterStore 8 (r 11) (textSafe.storeField 200 8 (by decide))
  have gRead := (readSaved gSafe m).trans g
  have pRead := (readSaved procSafe m).trans proc
  have nextRead := (readSaved nextSafe m).trans next
  have endRead := (readSaved endSafe m).trans ending
  rv_block mapped
  rv_block m1
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  rv_block m1
  rw [← BitVec.add_assoc (r 2)]
  rv_block m2
  rw [← BitVec.add_assoc (r 2)]
  rv_block m3 38
  unfold nextSlot at nextRead
  unfold endSlot at endRead
  rw [BitVec.add_assoc] at nextRead endRead
  rw [gRead, pRead, nextRead, endRead, request]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { decide := true }) only [capacityRegs, frame, put_apply, ↓reduceIte]
  grind only

-- Keep the register restores independent of how the caller built the heap.
private theorem restore (s : Nat → Word) (m : Memory) (ra a0 a1 sp : Word)
    (hm : Text.Mapped Reserve.entry Reserve.image m)
    (a0Out : readLE m (s 2 + 192) 8 = a0) (a1Out : readLE m (s 2 + 200) 8 = a1)
    (raOut : readLE m (s 2) 8 = ra) (aligned : ra &&& ~~~1 = ra) (reset : s 2 + 216 = sp) :
    Finishes ⟨Reserve.entry + 50, s, m⟩ (fun t => t.pc = ra ∧ t.mem = m ∧
      t.regs = put (put (put (put (put s 24 (s 11 - s 24)) 10 a0) 11 a1) 1 ra) 2 sp) := by
  -- Cut after restoring the arguments, before loading the saved return PC.
  rv_block hm 58
  rw [a0Out, a1Out]
  rv_block hm
  rw [raOut, reset, aligned]
  exact ⟨rfl, trivial, rfl⟩

private theorem reserve : type_of% reserves_three := by
  intro r m machine p start limit mapped textSafe cursorCode g gSafe proc procSafe next
    nextSafe ending endSafe request room aligned
  apply Finishes.prepend (capacity r m machine p start limit mapped textSafe g gSafe
    proc procSafe next nextSafe ending endSafe request)
  have m3 := mappedSaved r mapped textSafe
  have m4 := m3.afterStore 8 (start + 24) cursorCode
  have bound : ¬limit.toNat < (start + (24 : Word)).toNat := by
    rw [BitVec.toNat_add]
    have fits := limit.isLt
    change ¬ limit.toNat < (start.toNat + 24) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨ra, a0, a1⟩ := savedWords r m
  let out := store64 (saved r m) (nextSlot p) (start + 24)
  have raOut : readLE out (frame (r 2)) 8 = r 1 :=
    ((saveBase nextSafe).flip.read_store _ _).trans ra
  have a0Out : readLE out (frame (r 2) + 192) 8 = r 10 :=
    ((nextSafe.flip.field 192 8 (by decide)).read_store _ _).trans a0
  have a1Out : readLE out (frame (r 2) + 200) 8 = r 11 :=
    ((nextSafe.flip.field 200 8 (by decide)).read_store _ _).trans a1
  rv_block m3
  simp (config := { decide := true }) only [capacityRegs, put_apply, ↓reduceIte]
  rw [ite_eq_right (fun h => bound (of_decide_eq_true h))]
  rv_block m3
  rw [← BitVec.add_assoc 0x2000 p]
  let regs := put (put (capacityRegs r p start limit) 31 0x2000) 31 (0x2000 + p)
  have reset : frame (r 2) + 216 = r 2 := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨before, t, trace, ret, step, pc, mem, eq⟩ :=
    restore regs out (r 1) (r 10) (r 11) (r 2) m4 a0Out a1Out raOut aligned reset
  refine ⟨before, t, trace, ret, step, pc, mem, ?_⟩
  rw [eq]
  funext i
  simp (config := { decide := true }) only [regs, capacityRegs, put_apply, ↓reduceIte,
    request, BitVec.add_sub_cancel]
  grind only

end Runtime

private theorem selected : type_of% entry_selects_width :=
  entry_selects_width_of_paths advance lookup

/-- With the write barrier off, a live one-byte token returns true and
publishes the same opcode and empty payload as the Script reader. -/
theorem returns_one_of_barrier_disabled : type_of% Tokenizer.returns_one_of_barrier_disabled :=
  returns_one_of_barrier_disabled_of_paths selected choose publish

/-- With space for three words, the enabled barrier advances its buffer
cursor and the tokenizer publishes the Lean token and advances the script view. -/
theorem returns_one_of_barrier_room : type_of% Tokenizer.returns_one_of_barrier_room :=
  returns_one_of_barrier_room_of_paths selected (oneByte_returns_enabled_of_paths choose
    (WriteBarrier.returns_from_trampoline_of_paths enter reserve) fill publish)

end BtcLean.Impl.ISA.RV64.Tokenizer
