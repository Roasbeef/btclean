import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # Ranges that the program only reads

  Checked claims:
  * `Given.byte`, `Given.field`, `Given.first`, `Given.spells`: the bytes of
    such a range survive all changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {al n : Nat}
  {bytes : List UInt8}

/-- The program may read these bytes and never writes them. -/
structure Given (p : Permissions) (al : Nat) (r : Word × Nat) : Prop where
  /-- The bytes can be read. -/
  shown : Shown p.readable al r
  /-- They are never written. -/
  fixed : Fixed p.writable r

/-- Every byte of a given range keeps its value. -/
theorem Given.byte (h : Given p al (a, n)) (keep : Frozen p m heap) {i : Nat} (lt : i < n) :
    heap (a + word i) = m (a + word i) := keep _ (h.fixed _ (hits_offset lt))

private theorem read_keep (h : ∀ i < n, heap (a + word i) = m (a + word i)) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i lt => h i (by omega)]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (h n (by omega))

/-- So does every field. -/
theorem Given.field (h : Given p al (a, n)) (keep : Frozen p m heap) (o k : Nat)
    (fit : o + k ≤ n) : readLE heap (a + word o) k = readLE m (a + word o) k :=
  read_keep fun i lt => by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact h.byte keep (by omega)

/-- And the first field. -/
theorem Given.first (h : Given p al (a, n)) (keep : Frozen p m heap) (k : Nat)
    (fit : k ≤ n) : readLE heap a k = readLE m a k :=
  read_keep fun _ lt => h.byte keep (by omega)

/-- The bytes at `a`. -/
def Spells (a : Word) (bytes : List UInt8) (m : Memory) : Prop :=
  ∀ i, ∀ lt : i < bytes.length, m (a + word i) = bytes[i].toBitVec

/-- Bytes inside a given range survive changes of writable bytes. -/
theorem Given.spells (h : Given p al (a, n)) (keep : Frozen p m heap) (o : Nat)
    (fit : o + bytes.length ≤ n) (k : Spells (a + word o) bytes m) :
    Spells (a + word o) bytes heap := fun i lt => by
  rw [← k i lt, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.byte keep (by omega)

end BtcLean.Impl.ISA.RV64.Chain
