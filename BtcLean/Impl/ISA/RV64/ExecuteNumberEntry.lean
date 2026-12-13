import BtcLean.Impl.ISA.RV64.ExecutePositiveEntry

/-!
  # RV64 PushInt allocation for small positive numbers

  PushInt serializes a Script number into a new byte slice. The
  caller passes the main stack header and a number from 1 to 16.

  Checked claims:
  * The linked positive branch saves its receiver, value and link
    and requests a byte slice of length zero and capacity nine.
  * Only the callee frame and argument slots change before the call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

/-- The saved words in the PushInt frame and its two argument slots. -/
def numberFrame (m : Memory) (sp link stack val : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link)
    (sp + 128) stack) (sp + 136) val) (sp + 104) val

/-- The stores before makeslice fit within the frame and argument slots. -/
theorem numberFrame_framed (m : Memory) (sp link stack val : Word) :
    Framed m (numberFrame m sp link stack val) sp 144 :=
  Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl))))

/-- The number, stack receiver and link can be read back from the frame. -/
theorem numberFrame_saved (m : Memory) (sp link stack val : Word) :
    let out := numberFrame m sp link stack val
    readLE out (sp + 0) 8 = link ∧ readLE out (sp + 104) 8 = val ∧
    readLE out (sp + 128) 8 = stack ∧ readLE out (sp + 136) 8 = val := by
  simp (disch := decide) only [numberFrame, DisjointRead.read_field, Scan.read_eight, and_self]

/-- With a small positive input the magnitude is the input itself.
PushInt calls the makeslice trampoline with the linked byte type,
zero length and capacity nine. -/
theorem requestNumber (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (safe : DisjointRead sp 144 btcdRV64PushIntBase btcdRV64PushInt.size)
    (write : Span p.writable sp 144) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 120) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 120).toNat)
    (low : 0 < (r 11).toNat) (high : (r 11).toNat ≤ 16) :
    CheckedArrives p ⟨btcdRV64PushIntBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64PushIntBase + 74 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧
      t.regs 11 = 0 ∧ t.regs 12 = 9 ∧ t.mem = numberFrame m sp (r 1) (r 10) (r 11)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block image
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have second := image.afterStore 8 (r 10) (safe.storeField 128 8 (by decide))
  rv_block second
  rw [ite_eq_right (by rw [beq_iff_eq]; intro eq; rw [eq] at low; contradiction)]
  rv_block second
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have third := second.afterStore 8 (r 11) (safe.storeField 136 8 (by decide))
  rv_block third
  rw [ite_eq_left (by
    apply decide_eq_true
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.reduceToNat]
    split_ifs <;> omega)]
  rv_block third
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := third.afterStore 8 (r 11) (safe.storeField 104 8 (by decide))
  rv_block last
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
