import BtcLean.Impl.ISA.RV64.EngineWitnessEqualBit
import BtcLean.Impl.ISA.RV64.ExecuteVerifyBit

/-!
  # The RV64 verification frame at the Boolean decision

  Checked claims:
  * PopBool's nested return preserves both saved caller links,
    the record pointer and the original error number.
  * All earlier stack items and the read-only images survive.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- Both linked helper calls end at the actual PopBool return. -/
theorem CheckedBit.trace (bit : CheckedBit s out u) : CheckedTrace permissions out u := by
  obtain ⟨⟨_, call, _, _, path, _, step, rfl⟩, _⟩ := bit
  exact call.trace.trans (path.tail step)

/-- Reads outside the verification helper, the two lower frames
and the main depth field still agree with the equality result. -/
theorem CheckedBit.read (bit : CheckedBit s out u)
    (away : DisjointRead checkPopSP 264 x n) (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE u.mem x n = readLE out.mem x n := by
  rw [bit.2.2.2.2.2.2.2, checkedMemory]
  exact (poppedAt_read (sp := checkPopSP) (vm := window 0 + 288) 2
    (away.storeField 0 160 (by decide)) depth (checkSaved out.mem)
    (btcdRV64AbstractVerifyBase + 54)).trans
    (checkFramed out.mem _ _ (away.storeField 160 104 (by decide)))

/-- All caller-protected images and inputs survive the pop. -/
theorem CheckedBit.kept (bit : CheckedBit s out u) :
    Core.Heap.Preserved live old 296 out.mem u.mem := by
  intro a n held gap
  exact bit.read (outside (by decide) (by decide) held gap)
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))

/-- Both live unlocking slots survive the nested call. -/
theorem CheckedBit.slots (bit : CheckedBit s out u) : PriorSlots (window 2) 2 out.mem u.mem := by
  have clear : DisjointRead checkPopSP 264 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  intro j hj off fit
  apply bit.read
  · simpa [StackPush.slot, word] using
      (clear.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  · simpa [StackPush.slot, word] using
      (depth.field (24 * j) 24 (by omega)).field off.toNat 8 fit

/-- Removing the Boolean restores depth two in the same stack array. -/
theorem CheckedBit.header (bit : CheckedBit s out u)
    (head : SliceAt out.mem (window 0 + 288) (window 2) 3 1003) :
    SliceAt u.mem (window 0 + 288) (window 2) 2 1003 := by
  refine ⟨(bit.read ?_ ?_).trans head.1, ?_, (bit.read ?_ ?_).trans head.2.2⟩
  case refine_3 =>
    rw [bit.2.2.2.2.2.2.2]
    exact Scan.read_eight ..
  all_goals apply separate <;> decide

/-- The stack still supplies the helper and wrapper links, the
actual opcode record and the error code after the final nipN. -/
theorem CheckedBit.saved (bit : CheckedBit s out u) :
    readLE u.mem checkSP 8 = btcdRV64OpcodeEqualVerifyBase + 68 ∧
    readLE u.mem (checkSP + 80) 8 = record btcdRV64OpcodesBase 136 ∧
    readLE u.mem (checkSP + 96) 8 = 21 ∧
    readLE u.mem verifySP 8 = readLE out.mem verifySP 8 := by
  rw [bit.2.2.2.2.2.2.2]
  unfold checkedMemory
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [poppedAt_read 2 (by apply separate <;> decide) (by apply separate <;> decide)]
    unfold checkSaved abstractFrame
  · iterate 2 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · rw [DisjointRead.read_store (by apply separate <;> decide), Scan.read_eight]
  · exact Scan.read_eight ..
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [DisjointRead.read_store]


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
