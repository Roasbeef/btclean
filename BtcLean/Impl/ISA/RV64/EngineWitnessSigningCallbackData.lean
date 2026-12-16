import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallbackCall

/-!
  # The preserved signing header and script bytes

  Checked claims:
  * The two effective slices remain at their measured offsets.
  * No header read extends into the new digest or table.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- Driver frames end below the working transaction, and their heap
objects start above the saved script. The prior working message and
the whole closure remain readable. -/
theorem TableFrame.read (held : TableFrame m heap) {a : Word} {n : Nat}
    (start : (signingSP + 72).toNat ≤ a.toNat) (stop : a.toNat + n ≤ singlePtr.toNat) :
    readLE heap a n = readLE m a n := by
  have endStack : (0x7000 : Word).toNat + (driverSP.toNat - 0x7000 + 152) ≤
      (signingSP + 72).toNat := by decide
  have beginHeap : singlePtr.toNat ≤ hashPtr.toNat := by decide
  exact held a n (separate (by decide) (by omega) (.inl (endStack.trans start)))
    (separate (by decide) (by omega) (.inr (stop.trans beginHeap)))

/-- Neither of the driver's intervals intersects the transaction arrays. -/
theorem TableFrame.low (held : TableFrame m heap) :
    Framed m heap 0x7000 (0x4070000 - 0x7000) := by
  intro a n gap
  exact held a n (gap.storeField 0 _ (by decide))
    (gap.storeField (hashPtr.toNat - 0x7000) _ (by decide))

/-- All eight working fields retain their true widths and effective lengths. -/
theorem TableFrame.header (held : TableFrame m heap)
    (fields : SigningView body i method m) : SigningView body i method heap := by
  obtain ⟨v, inRows, room, outRows, cap, lock⟩ := fields
  constructor
  all_goals
    simp (disch := decide) only [TxCopy.SigningSlice, TxCopy.OutputSlice, held.read]
  exacts [v, inRows, room, outRows, cap, lock]

/-- Both possible script sources retain their exact measured bytes.
The bound applies to the current length, independently of capacity. -/
theorem TableFrame.program (held : TableFrame m heap)
    (store : ptr = (if sig = h then deletionPtr else 0x9000))
    (fit : code.length ≤ 25)
    (before : ∀ j (hj : j < code.length), m (ptr + word j) = code[j].toBitVec)
    (k : Nat) (hk : k < code.length) : heap (ptr + word k) = code[k].toBitVec := by
  have atPtr : (signingSP + 72).toNat ≤ ptr.toNat := by rw [store]; split <;> decide
  have hi : ptr.toNat + code.length ≤ singlePtr.toNat := by
    rw [store]
    split <;> exact (Nat.add_le_add_left fit _).trans (by decide)
  have width : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have pos : (ptr + word k).toNat = ptr.toNat + (word k).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have eq := held.read (a := ptr + word k) (n := 1) (by omega) (by omega)
  rw [readByte, readByte] at eq
  have same : heap (ptr + word k) = m (ptr + word k) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact same.trans (before k hk)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
