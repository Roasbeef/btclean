import BtcLean.Impl.ISA.PackedError

/-!
  # Memory used by one Next call

  The Go caller reserves a local frame, a receiver spill in the
  incoming argument area and an 88-byte tokenizer. The runtime can
  use other memory subject to its own protected-byte contract.

  Checked claims:
  * A read outside all three regions survives their stores.
  * Such reads recover mapped code, script bytes and all opcode name fields.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)

/-- The caller's writes in a tokenizer invocation. -/
structure Footprint where
  /-- The first local stack byte, including any nested CALL slot. -/
  base : Word
  /-- The local stack size in bytes. -/
  size : Nat
  /-- The receiver spill in the incoming argument area. -/
  spill : Word
  /-- The tokenizer object. -/
  tok : Word

/-- This range misses the local frame, spill and receiver. -/
def Footprint.Away (w : Footprint) (p : Word) (n : Nat) : Prop :=
  DisjointRead w.base w.size p n ∧ Apart w.spill p n ∧ DisjointRead w.tok 88 p n

/-- Every read outside the three regions and protected from the runtime
is preserved by the whole call. -/
def Footprint.Preserves (w : Footprint) (protect : Word → Prop) (m out : Memory) : Prop :=
  ∀ p n, Span protect p n → w.Away p n → readLE out p n = readLE m p n

/-- A loaded image lies outside the caller's writes and the runtime
preserves all its bytes. -/
def Footprint.Image (w : Footprint) (protect : Word → Prop) (m : Memory)
    (p : Word) (code : Array (BitVec 8)) : Prop :=
  Text.Mapped p code m ∧ Span protect p code.size ∧ w.Away p code.size

variable {w : Footprint} {protect : Word → Prop} {m tmp out : Memory}
  {p a v : Word} {n k : Nat}

/-- Subranges of a disjoint read also avoid all three regions. -/
theorem Footprint.Away.field (h : w.Away p n) (off width : Nat) (fits : off + width ≤ n) :
    w.Away (p + BitVec.ofNat 64 off) width :=
  ⟨h.1.field off width fits, h.2.1.field off width fits, h.2.2.field off width fits⟩

/-- A store that misses every outside read preserves the same caller memory. -/
theorem Footprint.Preserves.write (ok : w.Preserves protect m tmp)
    (safe : ∀ a n, w.Away a n → DisjointRead p k a n) :
    w.Preserves protect m (storeLE k tmp p v) :=
  fun a n allow away => ((safe a n away).read_store _ _).trans (ok a n allow away)

/-- Protecting the underlying script outside the writes preserves every
byte, including bytes reached through a previously published data slice. -/
theorem Footprint.Preserves.byte (keep : w.Preserves protect m out)
    (covered : Span protect p n) (away : w.Away p n) {i : Nat} (hi : i < n) :
    out (p + word i) = m (p + word i) := by
  have eq := keep _ _ (covered.field i 1 (by omega)) (away.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A mapped image outside the caller's and runtime's writes is still mapped. -/
theorem Footprint.Image.after {code : Array (BitVec 8)}
    (img : w.Image protect m p code) (keep : w.Preserves protect m out) :
    Text.Mapped p code out :=
  fun i hi => (keep.byte img.2.1 img.2.2 hi).trans (img.1 i hi)

/-- The name fields in a protected opcode table outside the writes survive. -/
theorem Footprint.Preserves.names {segment : Nat × Nat}
    (keep : w.Preserves protect m out) (names : Names m p segment)
    (protectedTable : Span protect p (256 * 32)) (away : w.Away p (256 * 32)) :
    Names out p segment := by
  intro op
  have bound := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have offset : p + BitVec.ofNat 64 (op.toNat * 32) = record p op := by
    rw [BitVec.ofNat_mul, record, eq]
    rfl
  have all := protectedTable.field (op.toNat * 32) 32 (by omega)
  have clear := away.field (op.toNat * 32) 32 (by omega)
  rw [offset] at all clear
  dsimp only
  erw [keep _ _ (all.field 8 8 (by decide)) (clear.field 8 8 (by decide)),
    keep _ _ (all.field 16 8 (by decide)) (clear.field 16 8 (by decide))]
  exact names op

end BtcLean.Impl.ISA.Tokenizer
