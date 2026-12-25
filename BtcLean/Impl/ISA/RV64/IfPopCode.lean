import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.RV64.BoolPop
import BtcLean.Impl.ISA.RV64.HandlerBox

/-!
  # The code of btcd's popIfBool on RV64

  popIfBool takes the argument of OP_IF and OP_NOTIF off the main stack. Outside
  a tapscript it calls PopBool. In a tapscript the argument must be empty or the
  byte 1.

  Checked claims:
  * The entry reaches PopBool or, in a tapscript, nipN.
  * After nipN, popIfBool returns the value or converts an error.
-/

namespace BtcLean.Impl.ISA.RV64.IfPop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm ra : Word}

set_option hygiene false in
/-- Decode a stretch of popIfBool. The numbers are its start and its length. -/
macro "if_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64PopIfBool $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- popIfBool opens its frame. -/
theorem opened (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat)
    (write : Span p.writable sp 48) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopIfBoolBase + 28 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1)]) := by
  rw [show btcdRV64PopIfBoolBase = btcdRV64PopIfBoolBase + BitVec.ofNat 64 0 from rfl]
  if_piece 0 28
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- Outside a tapscript popIfBool calls PopBool. -/
theorem asksBool (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size) (self : r 10 = vm)
    (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (lax : readLE m vm 4 &&& 16384 = 0)
    (mode : readLE m (vm + 392) 8 = 0 ∨ readLE m (vm + 384) 8 = 0) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + 28, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64PopIfBoolBase + 250 ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m) := by
  have flags : DataAccess p.readable vm 4 :=
    ⟨by have := vm.isLt; omega, by simpa using read.field 0 4 (by decide)⟩
  have len : DataAccess p.readable (vm + 392) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have version : DataAccess p.readable (vm + 384) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  if_piece 28 222
  rw [self]
  refine ⟨len, ?_⟩
  by_cases none : readLE m (vm + 392) 8 = 0
  · rw [none, ite_eq_left (by decide)]
    rv_block mapped
    rv_block mapped
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, by rw [← self]; rfl, rfl⟩
  have zero := mode.resolve_left none
  rw [ite_eq_right (by simpa using none)]
  rv_block mapped
  rw [self, zero, ite_eq_right (by decide)]
  refine ⟨version, ?_⟩
  rv_block mapped
  rw [ite_eq_right (by simpa using none)]
  rv_block mapped
  rw [self, zero, ite_eq_right (by decide)]
  refine ⟨version, ?_⟩
  rv_block mapped
  rw [self]
  refine ⟨flags, ?_⟩
  rw [lax, ite_eq_left (by decide)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by rw [← self]; rfl, rfl⟩

/-- In a tapscript it calls nipN. -/
theorem asksNip (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size) (self : r 10 = vm)
    (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (some : readLE m (vm + 392) 8 ≠ 0) (one : readLE m (vm + 384) 8 = 1) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + 28, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64PopIfBoolBase + 82 ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  have len : DataAccess p.readable (vm + 392) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have version : DataAccess p.readable (vm + 384) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  if_piece 28 54
  rw [self]
  refine ⟨len, ?_⟩
  rw [ite_eq_right (by simpa using some)]
  rv_block mapped
  rw [self, one, ite_eq_left (by decide)]
  refine ⟨version, ?_⟩
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by rw [← self]; rfl, rfl, rfl⟩

/-- popIfBool returns the results of PopBool. -/
theorem hands (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + 250, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.mem = m) := by
  if_piece 250 8
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- An error of nipN goes to the caller. -/
theorem refused (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8)
    (bad : r 13 ≠ 0) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + 82, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 11 = r 13 ∧
        t.mem = m) := by
  if_piece 82 160
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- The empty value is false and the byte 1 is true. -/
theorem minimal {ptr : Word} {len : Nat} (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8)
    (fine : r 13 = 0) (at_ : r 10 = ptr) (size : r 11 = word len)
    (small : len = 0 ∨ len = 1 ∧ readLE m ptr 1 = 1 ∧ DataAccess p.readable ptr 1) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + 82, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = word len ∧
        t.regs 11 = 0 ∧ t.mem = m) := by
  if_piece 82 226
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [size]
  rcases small with rfl | ⟨rfl, one, access⟩
  · rw [ite_eq_right (by decide)]
    rv_block mapped
    rw [size, ite_eq_left (by decide)]
    rv_block mapped
    rv_block mapped
    rw [size, ite_eq_left (by decide)]
    rv_block mapped
    rw [stack, link]
    exact ⟨read, rfl, rfl, trivial⟩
  · rw [ite_eq_right (by decide)]
    rv_block mapped
    rw [size, ite_eq_right (by decide)]
    rv_block mapped
    rw [at_, one, ite_eq_left (by decide)]
    refine ⟨access, ?_⟩
    rv_block mapped
    rv_block mapped
    rw [size, ite_eq_right (by decide)]
    rv_block mapped
    rw [at_, one, ite_eq_right (by decide)]
    refine ⟨access, ?_⟩
    rv_block mapped
    rv_block mapped
    rv_block mapped
    rw [stack, link]
    exact ⟨read, rfl, rfl, trivial⟩

/-- From offset `off` popIfBool stores an error value and calls the conversion,
which returns to offset `next`. -/
def Fills (off next : Nat) (cond : (Nat → Word) → Memory → Permissions → Prop) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f : Word),
    Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m →
    TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size → r 2 = f →
    Span p.writable f 48 → f.toNat % 8 = 0 → cond r m p →
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧
        t.regs 1 = btcdRV64PopIfBoolBase + word next ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = f + word 24 ∧
        ∃ a b c, t.mem = puts m f [(24, 8, a), (32, 8, b), (40, 8, c)]

/-- A value with more than one byte is an error. -/
theorem long {len : Nat} (lt : 1 < len) (bound : len < 2 ^ 63) :
    Fills 82 208 fun r _ _ => r 13 = 0 ∧ r 11 = word len := by
  intro p r m f image run stack write align ⟨fine, size⟩
  refine region_enter (isa_region btcdRV64PopIfBool 82 126).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  have high : (word len).toInt = len := by
    rw [word, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [size, high, ite_eq_left (decide_eq_true (by change (1 : Int) < _; omega))]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- A value with another byte is an error. -/
theorem other :
    Fills 82 146 fun r m p => r 13 = 0 ∧ r 11 = 1 ∧ DataAccess p.readable (r 10) 1 ∧
      readLE m (r 10) 1 ≠ 1 := by
  intro p r m f image run stack write align ⟨fine, size, access, bad⟩
  refine region_enter (isa_region btcdRV64PopIfBool 82 126).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [size, ite_eq_right (by decide)]
  rv_block mapped
  rw [size, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨access, ?_⟩
  rw [ite_eq_right (by simpa using fun h => bad h.symm)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- After the conversion popIfBool returns the error. -/
theorem fails {off : Nat} (one : off = 146 ∨ off = 208)
    (image : Mapped btcdRV64PopIfBoolBase btcdRV64PopIfBool m)
    (run : TextAccess p btcdRV64PopIfBoolBase btcdRV64PopIfBool.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64PopIfBoolBase + word off, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 11 = btcdRV64ErrorITabBase ∧ t.mem = m) := by
  rcases one with rfl | rfl
  · if_piece 146 20
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩
  · if_piece 208 20
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.IfPop
