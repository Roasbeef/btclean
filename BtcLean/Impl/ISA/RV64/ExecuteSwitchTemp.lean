import BtcLean.Impl.ISA.RV64.ExecutePushFinish

/-!
  # The temporary locking tokenizer

  Checked claims:
  * Eleven stores clear the temporary. The following stores set its fields.
  * Step initializes all fields of the temporary tokenizer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

private theorem extendClear {a off : Word} {n : Nat} (next : off = BitVec.ofNat 64 n)
    (fits : n + 8 ≤ 2 ^ 64) :
    storeLE 8 (storeLE n m a 0) (a + off) 0 = storeLE (n + 8) m a 0 := by
  rw [next, clear_adjacent _ _ _ _ fits]

/-- Eleven linked stores clear the complete temporary tokenizer. -/
theorem clearTemporary (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stackSafe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stackWrite : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 982, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1028 ∧ t.regs = put r 12 (sp + 120) ∧
      t.mem = storeLE 88 m (sp + 120) 0) := by
  have span : Span p.writable (sp + 120) 88 := stackWrite.field 120 88 (by decide)
  have baseAlign := (Spend.rvSlot (off := 120) (n := 8) stackWrite aligned
    (by decide) (by decide) (by decide)).1
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot stackWrite aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 10
    apply continueFrame mapped stackSafe
    · exact Framed.write (by decide) (fun _ _ _ => rfl)
    intro image frame
    rv_block image
    simp only [← BitVec.add_assoc sp 120, store64]
    refine ⟨Spend.rvSlot span baseAlign (by decide) (by decide) (by decide), ?_⟩
    rw [extendClear (by decide) (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- These are the stores to the temporary, following the zero fill. -/
def temporary (m : Memory) (sp data len cap : Word) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
    (storeLE 2 m (sp + 144) 0) (sp + 120) data) (sp + 128) len)
      (sp + 136) cap) (sp + 192) 0) (sp + 200) 0) (sp + 152) (-1)

/-- The cleared temporary receives version zero and the locking slice. -/
theorem writeTemporary (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (flag : DisjointRead sp 296 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (top : r 2 = sp) (x : r 5 = 0) (y : r 9 = 0) (z : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 1028, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1074 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 12 = r 12 ∧
      t.mem = temporary m sp (r 7) (r 8) (r 6)) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  have half : DataAccess p.writable (sp + 144) 2 := by
    have a := (Spend.rvSlot (off := 144) (n := 8) write aligned
      (by decide) (by decide) (by decide)).1
    exact ⟨by omega, write.field 144 2 (by decide)⟩
  rv_block mapped
  rw [top, x]
  refine ⟨half, ?_⟩
  apply continueFrame mapped safe
  · exact Framed.write (by decide) initial
  intro image frame
  rv_block image
  iterate 6
    simp (config := { failIfUnchanged := false }) only [top, store64, y, z]
    rv_execute_store mapped safe write aligned
  rename_i finalImage written
  refine ⟨barrier, ?_⟩
  erw [written _ _ flag, disabled]
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

/-- The temporary tokenizer image after its eleven clears and seven field updates. -/
def readyTemporary (m : Memory) (sp data len cap : Word) : Memory :=
  temporary (storeLE 88 m (sp + 120) 0) sp data len cap

private theorem sub (sp i j : Word) : sp + i - (sp + j) = i - j := by
  rw [BitVec.add_comm sp i, ← BitVec.sub_sub, BitVec.add_sub_cancel]

/-- The version and cursor in the fourth word of the temporary are both zero. -/
theorem readyTemporary_zero (m : Memory) (sp data len cap : Word) :
    readLE (readyTemporary m sp data len cap) (sp + 144) 8 = 0 := by
  simp (disch := decide) only [readyTemporary, temporary, DisjointRead.read_field]
  simp (config := { decide := true }) only [readLE, storeLE, BitVec.add_assoc, sub, ↓reduceIte]

/-- The fifth word of the temporary contains the initial ordinal minus one. -/
theorem readyTemporary_ordinal (m : Memory) (sp data len cap : Word) :
    readLE (readyTemporary m sp data len cap) (sp + 152) 8 = 0xffffffff := by
  unfold readyTemporary temporary
  simp (config := { decide := true }) only [readLE, storeLE, BitVec.add_assoc, sub, ↓reduceIte]

/-- The temporary writes affect only the 88-byte stack slot. -/
theorem readyTemporary_framed (m : Memory) (sp data len cap : Word) :
    Framed m (readyTemporary m sp data len cap) (sp + 120) 88 := by
  have shift (a b : Word) (eq : a = 120 + b) : sp + a = sp + 120 + b := by
    rw [eq, BitVec.add_assoc]
  unfold readyTemporary temporary
  rw [shift 144 24 rfl, shift 128 8 rfl, shift 136 16 rfl, shift 152 32 rfl,
    shift 192 72 rfl, shift 200 80 rfl]
  iterate 5
    apply Framed.write
    · decide
  have atBase {heap : Memory} {v : Word} (h : Framed m heap (sp + 120) 88) :
      Framed m (storeLE 8 heap (sp + 120) v) (sp + 120) 88 := by
    simpa using (Framed.write (off := 0) (width := 8) (v := v) (by decide) h)
  apply atBase
  apply Framed.write (by decide)
  exact fun _ _ sep => sep.read_store _ _

end BtcLean.Impl.ISA.RV64.Execute
