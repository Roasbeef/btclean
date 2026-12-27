import BtcLean.Impl.ISA.RV64.Parse.HashOutputs

/-!
  # The hash of one witness item in Core on RV64

  Checked claims:
  * `hashItemSize`: the length of the item comes first.
  * `hashItem`: then its bytes, and the function goes on with the next item.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h b last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {x : CountedList UInt8} {i : Nat}

/-- The registers of the loop over the witness stacks. The current stack has the
number `i`. -/
structure HashStackRegs (r : Nat → Word) (cell : Word) (i : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The stream. -/
  u9 : u 9 = r 11
  /-- The transaction. -/
  u19 : u 19 = r 10
  /-- The number of the stack. -/
  u20 : u 20 = BitVec.ofNat 64 i
  /-- The offset of the input. -/
  u21 : u 21 = BitVec.ofNat 64 (104 * i)
  /-- The factor for the number of inputs. -/
  u22 : u 22 = 5675921253449092805#64
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- The factor for the number of items. -/
  u24 : u 24 = 12297829382473034411#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

/-- The function has hashed the item at `b` and goes on with the next one. -/
def ItemHashed (p : Permissions) (lib : Library) (cell h : Word) (r : Nat → Word) (m : Memory)
    (message left : List UInt8) (i : Nat) (b last : Word) (heap : Memory) (t : State) : Prop :=
  t.pc = (if last = b + 24#64 then coreRV64HashTxBase + 448#64
    else coreRV64HashTxBase + 414#64) ∧ HashStackRegs r cell i t.regs ∧
  t.regs 8 = b + 24#64 ∧ t.regs 18 = last ∧
  Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem

set_option maxRecDepth 65536 in
/-- The length of the item. -/
theorem hashItemSize (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (few : x.val.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (CompactSize.encode
      (UInt64.ofNat x.val.length) ++ left) heap)
    (row : ItemAt p b x.val heap) (regs : HashStackRegs r cell i u) (u8 : u 8 = b)
    (u18 : u 18 = last) :
    Leads p lib ⟨coreRV64HashTxBase + 414#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 426#64 ∧ HashStackRegs r cell i t.regs ∧ t.regs 8 = b ∧
      t.regs 18 = last ∧ Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  obtain ⟨⟨shown, fixed⟩, a, first, second, text⟩ := row
  have code' := s.env.code .hashTx
  rv_run code'
  rw [add_sub_cancel_word]
  refine (Hashing.compact sink short s (by rv_fact; decide) (by rv_fact) (by rv_fact) (by rv_fact)
    few).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  refine .done ⟨at_.trans (by simp only [↓readPut]; rfl), ?_, ?_, ?_, s, frozen⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  all_goals dsimp only; rv_fact

set_option maxRecDepth 65536 in
/-- The bytes of the item. -/
theorem hashItemBytes (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (x.val ++ left) heap)
    (row : ItemAt p b x.val heap) (regs : HashStackRegs r cell i u) (u8 : u 8 = b)
    (u18 : u 18 = last) :
    Leads p lib ⟨coreRV64HashTxBase + 426#64, u, heap⟩
      (ItemHashed p lib cell h r m message left i b last heap) := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  obtain ⟨⟨shown, fixed⟩, a, first, second, text⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  have turn (w : Nat → Word) (out : Memory) (s : Hashing p lib cell h r m message left out)
      (frozen : Frozen p heap out) (regs : HashStackRegs r cell i w) (w8 : w 8 = b)
      (w18 : w 18 = last) :
      Leads p lib ⟨coreRV64HashTxBase + 442#64, w, out⟩
        (ItemHashed p lib cell h r m message left i b last heap) := by
    have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
    have code' := s.env.code .hashTx
    rv_run code' 414 448
    refine .done ⟨rfl, ?_, ?_, ?_, s, frozen⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
    all_goals dsimp only; rv_fact
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have ⟨⟨shown', fixed'⟩, room, spells⟩ := text
  rv_run code'
  refine leads_branch (fun zero => ?_) fun some => ?_
  · have none : x.val.length = 0 := by
      have eq := congrArg BitVec.toNat zero
      rw [BitVec.toNat_add, toNat_small (by omega)] at eq
      omega
    rw [List.eq_nil_of_length_eq_zero none, List.nil_append] at s
    refine turn _ heap s (fun _ _ => rfl) ?_ (by rv_fact) (by rv_fact)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rv_run code'
    rw [add_sub_cancel_word]
    refine (Hashing.write (al := 1) (n := x.val.length) sink short s
      (by rv_fact; decide) (by rv_fact) (by rv_fact) (by rv_fact) rfl (by rv_fact; exact spells)
      (by rv_fact; exact shown') (by rv_side) (by rv_side)).bind fun t done => ?_
    obtain ⟨pc, w', m3⟩ := t
    obtain ⟨at', held, s, frozen, -⟩ := done
    dsimp only at at' held s frozen
    obtain rfl : pc = coreRV64HashTxBase + 442#64 := at'.trans (by simp only [↓readPut]; rfl)
    refine turn w' m3 s frozen ?_ (by rv_fact) (by rv_fact)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

/-- One item. -/
theorem hashItem (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (few : x.val.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (Codec.encode x ++ left) heap)
    (row : ItemAt p b x.val heap) (regs : HashStackRegs r cell i u) (u8 : u 8 = b)
    (u18 : u 18 = last) :
    Leads p lib ⟨coreRV64HashTxBase + 414#64, u, heap⟩
      (ItemHashed p lib cell h r m message left i b last heap) := by
  rw [encode_code, List.append_assoc] at s
  refine (hashItemSize sink short few s row regs u8 u18).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, regs, w8, w18, s, frozen⟩ := done
  dsimp only at at_ regs w8 w18 s frozen
  subst at_
  exact (hashItemBytes sink short s (row.frozen frozen) regs w8 w18).mono
    fun t ⟨at_, regs, w8, w18, s, more⟩ => ⟨at_, regs, w8, w18, s, frozen.trans more⟩

end BtcLean.Impl.ISA.RV64.Parse
