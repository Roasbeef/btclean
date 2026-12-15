import BtcLean.Impl.ISA.X86.ExecuteOpEndPush
import BtcLean.Impl.ISA.X86.EngineWitnessFindAt

/-!
  # The five x86-64 P2PKH opcode starts

  Checked claims:
  * At each live cursor the actual opcode is a twenty-byte
    push or exceeds OP_PUSHDATA4.
  * The pointer and frame stores preserve both scan inputs.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

open BtcLean.Impl.Btcd.RiscV (readByte)

/-- Only byte two begins a push. The other in-range cursors begin
ordinary one-byte instructions. -/
theorem FindView.instruction (view : FindView h bytes m)
    (cursor : idx ∈ [0, 1, 2, 23, 24, 25]) (small : idx < 25) :
    if idx = 2 then readLE m (0x9000 + word idx) 1 = 20 else
      78 < (readLE m (0x9000 + word idx) 1).toInt := by
  have size := view.size
  have program := view.script
  rw [keyHashEncoding size] at program
  have byte := program idx (by simp [size]; omega)
  rw [readByte, byte]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cursor
  rcases cursor with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.getElem_cons_zero]
    decide
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    decide
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    decide
  · simp only [List.getElem_cons_succ]
    simp only [List.getElem_append_right (by omega : h.length ≤ 20), size,
      Nat.reduceSub, List.getElem_cons_zero]
    decide
  · simp only [List.getElem_cons_succ]
    simp only [List.getElem_append_right (by omega : h.length ≤ 21), size,
      Nat.reduceSub, List.getElem_cons_succ, List.getElem_cons_zero]
    decide
  · omega

/-- The checked helper stores preserve all reads outside a 24-byte
interval, including the retained output and higher caller locals. -/
theorem opEndOutput {regs : Nat → Word} :
    Framed m (opEndSaved m (findSP - 8) regs) (findSP - 8) 24 := by
  intro a n gap
  have lo : DisjointRead (findSP - 8) 8 a n := by
    simpa using gap.storeField 0 8 (by decide)
  erw [opEndSaved, (gap.storeField 16 8 (by decide)).read_store, lo.read_store]

/-- The two helper stores lie within the deletion scratch interval. -/
theorem opEndFrame {regs : Nat → Word} :
    FindFrame m (opEndSaved m (findSP - 8) regs) := by
  apply FindFrame.locals
  exact fun a n gap => opEndOutput a n (by simpa using gap.storeField 0 24 (by decide))

/-- The saved link stays between the incoming BP and pointer, and
BP is restored from the low word of the frame. -/
theorem opEndLinks (m : Memory) (regs : Nat → Word) :
    readLE (opEndSaved m (findSP - 8) regs) (findSP - 8 + 8) 8 = readLE m findSP 8 ∧
    readLE (opEndSaved m (findSP - 8) regs) (findSP - 8) 8 = regs 5 := by
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [opEndSaved, DisjointRead.read_store, readLE_store64, BitVec.sub_add_cancel, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
