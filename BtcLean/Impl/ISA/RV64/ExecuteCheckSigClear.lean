import BtcLean.Impl.ISA.RV64.ExecuteCheckSigEnter
import BtcLean.Impl.ISA.RegionLiteral

/-!
  # The two clear loops inside RV64 opcodeCheckSig

  Checked claims:
  * Both loop bodies preserve the engine and the signature slice.
  * The cursor advances through one 64-byte group and selects the linked branch.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}

private def clears := isa_region btcdRV64OpcodeCheckSig 330 56

/-- The two zero loops, including the four stores after their back
edges, have identical bytes in the linked handler. -/
def clearCode := clears.val

/-- The first loop starts at opcodeCheckSig +330. -/
theorem clearCode_first : clearCode = ISA.region btcdRV64OpcodeCheckSig 330 56 :=
  clears.property

/-- The second loop uses the same code at opcodeCheckSig +1656. -/
theorem clearCode_second : clearCode = ISA.region btcdRV64OpcodeCheckSig 1656 56 :=
  (isa_region btcdRV64OpcodeCheckSig 1656 56).property

variable {atPC : Word}

/-- The two identical zero loops preserve the stack pointer,
thread, engine and signature arguments. -/
def SignatureRegs (r q : Nat → Word) : Prop :=
  q 2 = r 2 ∧ q 27 = r 27 ∧ q 16 = r 16 ∧ q 10 = r 10 ∧ q 11 = r 11 ∧ q 12 = r 12

/-- The relevant register equalities compose across the two clear loops. -/
theorem SignatureRegs.trans {q z : Nat → Word} (first : SignatureRegs r q)
    (next : SignatureRegs q z) : SignatureRegs r z := by
  obtain ⟨a, b, c, d, e, f⟩ := first
  obtain ⟨i, j, k, l, m, n⟩ := next
  exact ⟨i.trans a, j.trans b, k.trans c, l.trans d, m.trans e, n.trans f⟩

/-- These three additional words carry the signature inside the verifier. -/
def SecondSliceRegs (r q : Nat → Word) : Prop :=
  q 13 = r 13 ∧ q 14 = r 14 ∧ q 15 = r 15

/-- All three words remain intact across consecutive clear groups. -/
theorem SecondSliceRegs.trans {q z : Nat → Word} (first : SecondSliceRegs r q)
    (next : SecondSliceRegs q z) : SecondSliceRegs r z :=
  ⟨next.1.trans first.1, next.2.1.trans first.2.1, next.2.2.trans first.2.2⟩

/-- An aligned spill within the writable frame retains the entire
disjoint code image for the following checked instructions. -/
theorem frameStore {bytes : Array (BitVec 8)}
    {off pc value : Word} {n : Nat} {post : State → Prop}
    (image : Mapped atPC bytes m)
    (safe : DisjointRead sp n atPC bytes.size)
    (write : Span p.writable sp n) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + 8 ≤ n) (slot : off.toNat % 8 = 0)
    (next : Mapped atPC bytes
      (storeLE 8 m (sp + off) value) →
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + off) value⟩ post) :
    DataAccess p.writable (sp + off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + off) value⟩ post :=
  ⟨Spend.rvSlot write aligned fits (by decide) slot,
    next (image.afterStore 8 value (by
      have gap := safe.storeField off.toNat 8 fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩

/-- The back edge preserves the engine, both full slice arguments
and the two stack registers. -/
theorem clearGroupAll (mapped : Mapped atPC clearCode m)
    (ex : TextAccess p atPC clearCode.size)
    (safe : DisjointRead sp 64 atPC clearCode.size)
    (write : Span p.writable sp 64) (aligned : sp.toNat % 8 = 0) (dst : r 5 = sp) :
    CheckedArrives p ⟨atPC + 0, r, m⟩ (fun t =>
      t.pc = (if r 6 = sp + 64 then atPC + 40 else atPC) ∧
      SignatureRegs r t.regs ∧ t.regs 6 = r 6 ∧ t.regs 5 = sp + 64 ∧
      Framed m t.mem sp 64 ∧ SecondSliceRegs r t.regs) := by
  rv_block mapped
  simp only [dst, store64]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 8) write aligned (by decide) (by decide)
      (by decide)
  have mapped : Mapped atPC clearCode
      (storeLE 8 m sp 0) := mapped.afterStore 8 0
        (by
        have gap := safe.storeField 0 8 (by decide)
        rw [show sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero sp] at gap
        exact gap)
  iterate 7
    rv_block mapped
    simp only [dst, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  simp only [dst, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨_, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · simp only [bne_iff_ne, Ne, ite_not, BitVec.add_zero]
    split <;> rfl
  · iterate 7 apply Framed.write (by decide)
    intro a k gap
    exact DisjointRead.read_store (by simpa using gap.storeField 0 8 (by decide)) _ _

/-- One iteration at either site clears eight words, advances by 64
bytes and branches according to the observed end pointer. -/
theorem clearGroup (mapped : Mapped atPC clearCode m)
    (ex : TextAccess p atPC clearCode.size)
    (safe : DisjointRead sp 64 atPC clearCode.size)
    (write : Span p.writable sp 64) (aligned : sp.toNat % 8 = 0) (dst : r 5 = sp) :
    CheckedArrives p ⟨atPC + 0, r, m⟩ (fun t =>
      t.pc = (if r 6 = sp + 64 then atPC + 40 else atPC) ∧
      SignatureRegs r t.regs ∧ t.regs 6 = r 6 ∧ t.regs 5 = sp + 64 ∧
      Framed m t.mem sp 64) := by
  obtain ⟨t, trace, pc, regs, stop, ptr, frame, _⟩ :=
    clearGroupAll mapped ex safe write aligned dst
  exact ⟨t, trace, pc, regs, stop, ptr, frame⟩

/-- The four final stores after the back edge stay in the last 32
bytes of the object and preserve the signature and engine. -/
theorem clearEnd (mapped : Mapped atPC clearCode m)
    (ex : TextAccess p atPC clearCode.size)
    (safe : DisjointRead sp 32 atPC clearCode.size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0) (dst : r 5 = sp) :
    CheckedArrives p ⟨atPC + 40, r, m⟩ (fun t =>
      t.pc = atPC + 56 ∧ t.regs = r ∧ Framed m t.mem sp 32) := by
  rv_block mapped
  simp only [dst, store64]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 8) write aligned (by decide) (by decide)
      (by decide)
  have mapped : Mapped atPC clearCode
      (storeLE 8 m sp 0) := mapped.afterStore 8 0
        (by
        have gap := safe.storeField 0 8 (by decide)
        rw [show sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero sp] at gap
        exact gap)
  iterate 3
    rv_block mapped
    simp only [dst, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  iterate 3 apply Framed.write (by decide)
  intro a k gap
  exact DisjointRead.read_store (by simpa using gap.storeField 0 8 (by decide)) _ _

end BtcLean.Impl.ISA.RV64.Execute
