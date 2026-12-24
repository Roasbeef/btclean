import BtcLean.Impl.ISA.GoFrame

/-!
  # The closure of the btcd BIP143 serializer

  calcWitnessSignatureHashRaw passes a closure to DoubleHashRaw. It captures
  the transaction, the hash type, the cached hashes, the index, the script
  code and the amount. The serializer first copies them into its frame.

  Checked claims:
  * The captured values survive every store to the frame, and as inputs they
    keep their values during the whole run.
-/

namespace BtcLean.Impl.ISA.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The values that the closure captures. -/
structure Args where
  /-- The transaction. -/
  tx : Word
  /-- The hash type. -/
  hashType : UInt32
  /-- The three cached hashes. -/
  hashes : Word
  /-- The index of the signed input. -/
  index : Word
  /-- The first byte of the script code. -/
  script : Word
  /-- The length of the script code. -/
  size : Word
  /-- The capacity of the script slice. -/
  cap : Word
  /-- The amount of the spent output. -/
  amount : Word

namespace Args

/-- The closure holds the values at their linked offsets. -/
def Captured (v : Args) (m : Memory) (c : Word) : Prop :=
  readLE m (c + 8) 8 = v.tx ∧ readLE m (c + 16) 4 = v.hashType.toBitVec.zeroExtend 64 ∧
    readLE m (c + 24) 8 = v.hashes ∧ readLE m (c + 32) 8 = v.index ∧
    readLE m (c + 40) 8 = v.script ∧ readLE m (c + 48) 8 = v.size ∧
    readLE m (c + 56) 8 = v.cap ∧ readLE m (c + 64) 8 = v.amount

variable {p : Permissions} {H : GoHeap} {v : Args} {m start : Memory} {c a w g : Word} {n : Nat}
  {I : Word → Prop}

/-- A store outside the closure keeps the values. -/
theorem Captured.store (h : v.Captured m c) (apart : DisjointRead a n c 72) (w : Word) :
    v.Captured (storeLE n m a w) c := by
  have keep (off k : Nat) (fits : off + k ≤ 72) :
      readLE (storeLE n m a w) (c + word off) k = readLE m (c + word off) k :=
    (apart.field off k fits).read_store m w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(keep 8 8 (by decide)).trans h1, (keep 16 4 (by decide)).trans h2,
    (keep 24 8 (by decide)).trans h3, (keep 32 8 (by decide)).trans h4,
    (keep 40 8 (by decide)).trans h5, (keep 48 8 (by decide)).trans h6,
    (keep 56 8 (by decide)).trans h7, (keep 64 8 (by decide)).trans h8⟩

/-- The captured values are inputs. -/
theorem Captured.now {A : StackArea} (h : v.Captured start c) (span : Span I c 72)
    (f : GoFrame p H A g I start m) : v.Captured m c := by
  have keep (off k : Nat) (fits : off + k ≤ 72) :
      readLE m (c + word off) k = readLE start (c + word off) k := f.read (span.field off k fits)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(keep 8 8 (by decide)).trans h1, (keep 16 4 (by decide)).trans h2,
    (keep 24 8 (by decide)).trans h3, (keep 32 8 (by decide)).trans h4,
    (keep 40 8 (by decide)).trans h5, (keep 48 8 (by decide)).trans h6,
    (keep 56 8 (by decide)).trans h7, (keep 64 8 (by decide)).trans h8⟩

end Args

end BtcLean.Impl.ISA.Segwit
