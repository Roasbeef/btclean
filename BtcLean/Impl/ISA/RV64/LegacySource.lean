import BtcLean.Impl.ISA.RV64.LegacyHeld

/-!
  # The start of the edits in RV64 calcSignatureHash

  The edits start from the surroundings of the call, the filtered script and a
  hash type outside the exceptional case.

  Checked claims:
  * The edits write only the frame and the new records.
  * Bytes that were in use before the copy keep their value.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Aligned)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {method : UInt8} {m heap : Memory} {ptr len cap x : Word} {s t : State} {b : Spend.CopyBlocks}
  {q j : Nat}

/-- What the edits start from: the surroundings of the call, the filtered
script, and the ordinary case of the hash type. The memory is the one before
the transaction copy. -/
structure Source (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (code : List UInt8) (method : UInt8) (ptr : Word) (m : Memory) : Prop where
  /-- The surroundings of the call. -/
  env : Env p H S c code m
  /-- The filtered script. -/
  bytes : Stored ptr (removeCodeSeparators code) m
  /-- It stays in place. -/
  own : Span (Input p H S c m) ptr (removeCodeSeparators code).length
  /-- The script is short. -/
  short : (removeCodeSeparators code).length < 2 ^ 31
  /-- The signed input exists. -/
  valid : c.index < count m (c.tx + 8)
  /-- SIGHASH_SINGLE has its output. -/
  regular : ¬(isSingle method.toUInt32 = true ∧ count m (c.tx + 32) ≤ c.index)

/-- The address of the edited copy. -/
def Call.work (c : Call) : Word := c.sp + 72

/-- The script that the signed input receives. -/
def Source.script (src : Source p H S c code method ptr m) : Script :=
  strippedScript code (src.short.trans (by decide))

/-- The edits write only the frame and the new records. -/
theorem Ready.spared (ready : Ready p H S c method ptr len cap m b s) (frame : Frame p H S c size)
    (signed : Signed (c.copy b m) s.mem c.index ptr len c.thread method t)
    (used : H.live m x) (off : c.Off S x) : t.mem x = s.mem x := by
  refine edits_writes signed.writes x fun r mem => ?_
  have spare {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32))) :
      r.2 ≤ (x - r.1).toNat := by
    have gap := GoHeap.free_apart (H := H) (b := x) (k := 1) (ready.fresh r mem)
      ⟨by have := x.isLt; omega, fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa using used⟩ 0 (by decide)
    simpa using gap
  simp only [Copy.writes, Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have away := frame.off_high (off := 0) (n := 296) off (by decide)
    rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away
  · exact spare (r := (b.inRow, 96 * count m (c.tx + 8))) (by simp [Spend.CopyBlocks.ranges])
  exact spare (r := (b.outRow, 32 * count m (c.tx + 32))) (by simp [Spend.CopyBlocks.ranges])

/-- Bytes that were in use before the copy keep their value. -/
theorem Ready.edited (ready : Ready p H S c method ptr len cap m b s) (frame : Frame p H S c size)
    (signed : Signed (c.copy b m) s.mem c.index ptr len c.thread method t) :
    Calm H S c (Clone.cost H m c.tx) m t.mem where
  grown := ready.calm.grown.then fun x mine =>
    ready.spared frame signed (H.self _ _ mine) (frame.records x mine)
  kept x safe off := (ready.spared frame signed safe.live off).trans (ready.calm.kept x safe off)
  link i hi := by
    refine (signed.writes _ fun r mem => ?_).trans (ready.calm.link i hi)
    simp only [Copy.edits, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.reduceToNat]
      omega
    · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.reduceToNat]
      omega
    exact ready.place.frame r mem _ (by omega)

end BtcLean.Impl.ISA.RV64.Legacy
