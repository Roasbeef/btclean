import BtcLean.Impl.ISA.Core.Copy

/-!
  # Publishing the payload in an existing vector

  Both loops copy bytes before the reader updates the finish pointer.
  A push of zero bytes skips the copy and the finish store. The same
  contract covers both cases.

  Checked claims:
  * Updating the finish after the copy preserves the existing allocation.
  * The caller sees the bytes selected by Token.read.
  * The copy and header stores preserve all disjoint reads.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The caller expects an empty vector on failure or the parsed token's data. -/
def payload (bytes : List UInt8) : List UInt8 :=
  match Scan.read bytes with
  | none => []
  | some (token, _) => token.data

/-- The three pointer fields describe the returned bytes in the given allocation. -/
def Holds (m : Memory) (vec buf limit : Word) (data : List UInt8) : Prop :=
  Header m vec buf (buf + word data.length) limit ∧
    ∀ i, ∀ hi : i < data.length, m (buf + word i) = data[i].toBitVec

/-- The reader extended an empty vector using only its existing storage. -/
def Filled (m out : Memory) (vec buf limit src : Word) (n : Nat) : Prop :=
  Header out vec buf (buf + word n) limit ∧
    ∃ heap, Copy.Prefix m heap src buf n n ∧ Framed heap out vec 24

variable {m heap out : Memory} {vec buf limit src stop addr : Word} {n width : Nat}
  {op : UInt8} {tail : List UInt8} {k : Nat}

/-- For a zero-length push the cleared header already has the right length. -/
theorem Header.empty (h : Header m vec buf buf limit) : Filled m m vec buf limit src 0 :=
  ⟨by simpa [word] using h, m, Copy.start, fun _ _ _ => rfl⟩

/-- A finish store after the byte loop updates the length without moving the
buffer or changing the allocation limit. -/
theorem Header.filled (h : Header m vec buf buf limit) (safe : DisjointRead buf n vec 24)
    (copied : Copy.Prefix m heap src buf n n) :
    Filled m (store64 heap (vec + 8) (buf + word n)) vec buf limit src n := by
  have saved := h.after (out := heap) fun i hi => copied.1 _ _ (safe.field i 8 hi)
  exact ⟨saved.setFinish _, heap, copied, Framed.write (by decide) (fun _ _ _ => rfl)⟩

/-- Disjoint reads retain their values through both the copy and the finish store. -/
theorem Filled.read (h : Filled m out vec buf limit src n)
    (hdr : DisjointRead vec 24 addr width) (dst : DisjointRead buf n addr width) :
    readLE out addr width = readLE m addr width := by
  obtain ⟨_, _, copy, frame⟩ := h
  exact (frame _ _ hdr).trans (copy.1 _ _ dst)

/-- With the decoded length and a complete payload, the vector contains
the exact bytes that Token.read returned for this push. -/
theorem Filled.holds (h : Filled m out vec buf limit src n) (safe : DisjointRead buf n vec 24)
    (view : ScriptRange m src stop (tail.drop k)) (push : Payload op tail k n)
    (fit : n ≤ (tail.drop k).length) :
    Holds out vec buf limit (payload (op :: tail)) := by
  obtain ⟨header, _, copy, frame⟩ := h
  have chosen : payload (op :: tail) = (tail.drop k).take n := by
    rw [payload, Scan.read, push.2.2.2, ite_eq_left fit]
  rw [chosen]
  have len : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fit]
  refine ⟨by rw [len]; exact header, ?_⟩
  intro i hi
  exact (frame.byte safe.flip (show i < n by omega)).trans (copy.contents view fit i hi)

/-- Stores outside the vector and contents leave the result visible to
the caller. -/
theorem Holds.kept {w : Area} {data : List UInt8} (h : Holds m vec buf limit data)
    (hdr : w.Away vec 24) (dst : w.Away buf data.length) (keep : w.Kept m out) :
    Holds out vec buf limit data :=
  ⟨h.1.kept hdr keep, fun i hi => (keep.byte dst hi).trans (h.2 i hi)⟩

end BtcLean.Impl.ISA.Core.Output
