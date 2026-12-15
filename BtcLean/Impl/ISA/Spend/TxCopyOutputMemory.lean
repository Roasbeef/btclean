import BtcLean.Impl.ISA.Initial

/-!
  # Word and byte readback for a copied transaction output

  The amount, length and capacity are stored before the script pointer.
  All four fields refer to the originally read output.

  Checked claims:
  * Equality of all loaded words gives bytewise equality.
  * The four stores preserve all outside bytes and reproduce the
    complete 32-byte source record.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

variable {m heap : Memory}

private theorem lane (m : Memory) (a : Word) (i : Fin 8) :
    ((readLE m a 8) >>> (8 * i.val)).truncate 8 = m (a + word i.val) := by
  obtain ⟨i, hi⟩ := i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE, word]

/-- Equal words throughout two regions give identical bytes at every offset. -/
theorem cloneBytes {src dst : Word} {n j : Nat}
    (eqWord : ∀ k, k < n → readLE heap (dst + word (8 * k)) 8 = readLE m (src + word (8 * k)) 8)
    (lt : j < 8 * n) : heap (dst + word j) = m (src + word j) := by
  let b : Fin 8 := ⟨j % 8, by omega⟩
  have addr : word (8 * (j / 8)) + word b.val = word j := by
    rw [word, word, ← BitVec.ofNat_add, show 8 * (j / 8) + b.val = j by dsimp [b]; omega]
  have eq := congrArg (fun v : Word => (v >>> (8 * b.val)).truncate 8)
    (eqWord (j / 8) (by omega))
  rw [lane _ _ b, lane _ _ b, BitVec.add_assoc, BitVec.add_assoc src, addr] at eq
  exact eq

variable {src dst : Word}

/-- The four stores publish value, script length and capacity, then script pointer. -/
def outputWrites (m : Memory) (src dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m dst (readLE m src 8))
      (dst + 16) (readLE m (src + 16) 8))
    (dst + 24) (readLE m (src + 24) 8))
    (dst + 8) (readLE m (src + 8) 8)

/-- The four stores are confined to this output row. -/
theorem outputWrites_frame : Framed m (outputWrites m src dst) dst 32 := by
  unfold outputWrites
  iterate 3 apply Framed.write (by decide)
  intro a k away
  have gap : DisjointRead dst 8 a k := by simpa using away.storeField 0 8 (by decide)
  exact gap.read_store ..

/-- Every offset in the output row reads the original source byte. -/
theorem outputWrites_byte {j : Nat} (lt : j < 32) :
    outputWrites m src dst (dst + word j) = m (src + word j) := by
  apply cloneBytes (n := 4) _ lt
  intro k hk
  unfold outputWrites
  rw [show storeLE 8 m dst = storeLE 8 m (dst + 0) by simp]
  interval_cases k <;> simp (disch := decide) only [word, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight]
  simp

end BtcLean.Impl.ISA.Spend.TxCopy
