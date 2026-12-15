import BtcLean.Impl.ISA.RV64.ExecuteOpEndAdvance
import BtcLean.Impl.ISA.RV64.EngineWitnessFindAt

/-!
  # Opcode reads at the five real P2PKH boundaries

  Checked claims:
  * The bytes at offsets zero, one, 23 and 24 select single-byte
    opcodes, and offset two selects the direct twenty-byte push.
  * The reader's two actual stores preserve those input bytes,
    both enclosing links and the output.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The four ordinary opcodes are above 78. The push length at
offset two is 20, independently of all bytes inside the push. -/
theorem FindView.instruction (view : FindView h bytes m)
    (cursor : idx ∈ [0, 1, 2, 23, 24, 25]) (inBounds : idx < 25) :
    if idx = 2 then readLE m (0x9000 + word idx) 1 = 20 else
      78 < (readLE m (0x9000 + word idx) 1).toInt := by
  have size := view.size
  have script := view.script
  rw [keyHashEncoding view.size] at script
  have byte := script idx (by simp [view.size]; omega)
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
    simp only [List.getElem_append_right (by omega : h.length ≤ 20), view.size,
      Nat.reduceSub, List.getElem_cons_zero]
    decide
  · simp only [List.getElem_cons_succ]
    simp only [List.getElem_append_right (by omega : h.length ≤ 21), view.size,
      Nat.reduceSub, List.getElem_cons_succ, List.getElem_cons_zero]
    decide
  · omega

/-- The helper's own saved link and one pointer spill do not
overwrite the enclosing link in the word between them. -/
theorem opEndFrame {q : Nat → Word} :
    FindFrame m (opEndSaved m (findSP - 8) q) := by
  intro a k lo hi _
  unfold opEndSaved
  rw [show findSP - 8 + 16 = findSP + 8 by decide, show findSP - 8 + 0 = findSP - 8 by decide]
  have field : DisjointRead (findSP + 8) 8 a k := hi.storeField 0 8 (by decide)
  rw [field.read_store, lo.read_store]

/-- No store by scriptOpEnd changes the copied output. -/
theorem opEndOutput {q : Nat → Word} :
    Framed m (opEndSaved m (findSP - 8) q) (findSP - 8) 24 := by
  unfold opEndSaved
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
