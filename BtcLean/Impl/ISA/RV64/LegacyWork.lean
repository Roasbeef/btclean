import BtcLean.Impl.ISA.RV64.LegacyEdited
import BtcLean.Impl.ISA.Spend.SigningEdited
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # The edited transaction inside RV64 calcSignatureHash

  Checked claims:
  * The edited copy decodes to the transaction that the legacy hash signs.
  * Every byte of it can be read, is aligned where Go loads whole words, and
    lies outside everything that the hash call may write.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Aligned Full)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {method : UInt8} {m heap : Memory} {ptr len cap x : Word} {s t : State} {b : Spend.CopyBlocks}
  {q j : Nat}

/-- Everything known at the allocation of the result. -/
private structure At (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (code : List UInt8) (method : UInt8) (ptr : Word) (m : Memory) (b : Spend.CopyBlocks)
    (mid heap : Memory) : Prop where
  place : Place p (c.copy b m)
  fixed : Fixed (c.copy b m) heap
  calm : Calm H S c (Clone.cost H m c.tx) m heap
  held : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), ∀ i < r.2,
    Held p H S c heap (r.1 + word i)
  version : (readLE heap (c.sp + 72) 8).truncate 32 = (readLE m c.tx 8).truncate 32
  lockTime : (readLE heap (c.sp + 128) 8).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32
  input : ∀ j < count m (c.tx + 8), ∀ i < 96,
    mid ((c.copy b m).input j + word i) = m (entry m (c.tx + 8) j + word i)
  output : ∀ j < count m (c.tx + 32), ∀ i < 32,
    mid ((c.copy b m).output j + word i) = m (entry m (c.tx + 32) j + word i)
  rows : Rows (c.copy b m) mid c.index ptr (word (removeCodeSeparators code).length)
    (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) heap
  ins : readLE heap (c.sp + 80) 8 =
    if anyoneCanPay method.toUInt32 then b.ins + word (8 * c.index) else b.ins
  numIn : readLE heap (c.sp + 88) 8 =
    if anyoneCanPay method.toUInt32 then 1 else word (count m (c.tx + 8))
  outs : readLE heap (c.sp + 104) 8 = b.outs
  numOut : readLE heap (c.sp + 112) 8 = word (keptOutputs (c.copy b m) c.index method)

private theorem Ready.at_ (ready : Ready p H S c method ptr
      (word (removeCodeSeparators code).length) cap m b s)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (signed : Signed (c.copy b m) s.mem c.index ptr (word (removeCodeSeparators code).length)
      c.thread method t) : At p H S c code method ptr m b s.mem t.mem := by
  have calm := ready.edited frame signed
  have same : H.live t.mem = H.live s.mem := (H.view _ _ fun x mine =>
    ready.spared frame signed (H.self _ _ mine) (frame.records x mine)).1
  have clear (off : Nat) (fits : off + 8 ≤ 296)
      (gap : off + 8 ≤ 80 ∨ 104 ≤ off ∧ off + 8 ≤ 112 ∨ 120 ≤ off) :
      Clear (c.copy b m).edits (c.sp + BitVec.ofNat 64 off) 8 := by
    intro r mem
    simp only [Copy.edits, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · apply DisjointRead.atOffsets
      intro j
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    · apply DisjointRead.atOffsets
      intro j
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    exact (ready.place.frame r mem).field off 8 fits
  have keep (off : Nat) (fits : off + 8 ≤ 296)
      (gap : off + 8 ≤ 80 ∨ 104 ≤ off ∧ off + 8 ≤ 112 ∨ 120 ≤ off) :=
    signed.writes.read (clear off fits gap)
  exact {
    place := ready.place
    fixed := ready.fixed.after ready.place (edits_writes signed.writes)
    calm := calm
    held := fun r mem i hi => off_held frame ((ready.read r mem).2 i hi)
      (GoHeap.fresh_safe src.env.whole (ready.fresh r mem i hi)
        (by rw [same]; exact ready.live r mem i hi))
      (src.env.free_off frame (ready.fresh r mem i hi))
    version := (congrArg _ (keep 72 (by decide) (by decide))).trans ready.version
    lockTime := (congrArg _ (keep 128 (by decide) (by decide))).trans ready.lockTime
    input := ready.input
    output := ready.output
    rows := signed.rows
    ins := signed.ins
    numIn := signed.numIn
    outs := (keep 104 (by decide) (by decide)).trans ready.head.outs
    numOut := signed.numOut }

variable {mid : Memory}

/-- A byte that the caller owns is held. -/
private theorem At.caller (h : At p H S c code method ptr m b mid heap)
    (frame : Frame p H S c size) {a : Word} {n : Nat} (span : Span (Input p H S c m) a n) :
    Span (Held p H S c heap) a n := span.mono fun x input => by
  have now := input.after h.calm
  exact off_held frame now.read now.safe now.away

private theorem At.header (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length) :
    Span (Held p H S c heap) c.work 64 := by
  have here := src.env.after frame h.calm
  have area := here.area.1
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Call.work, BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  have at_ : c.work + word i = c.sp + word (72 + i) := by
    rw [Call.work, BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have deep := frame.deep
  have bound := c.sp.isLt
  rw [show c.work + BitVec.ofNat 64 i = _ from at_]
  refine ⟨?_, here.area.2 _ (by omega), ?_, ?_⟩
  · exact (h.place.read.2 (72 + i) (by omega))
  · rw [BitVec.toNat_sub, below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

/-- The facts in the form that both targets share. -/
private theorem At.worked (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length) :
    Worked (Held p H S c heap) m mid heap c.tx c.work (c.copy b m) c.index src.script
      method ptr := by
  have block {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)))
      (fits : r.1.toNat + r.2 ≤ 2 ^ 64) : Span (Held p H S c heap) r.1 r.2 :=
    ⟨fits, h.held r mem⟩
  exact {
    numIn := rfl
    numOut := rfl
    header := h.header src frame
    ins := block (r := (b.ins, 8 * count m (c.tx + 8)))
      (by simp [Spend.CopyBlocks.ranges]) h.place.ins.1
    outs := block (r := (b.outs, 8 * count m (c.tx + 32)))
      (by simp [Spend.CopyBlocks.ranges]) h.place.outs.1
    inRow := block (r := (b.inRow, 96 * count m (c.tx + 8)))
      (by simp [Spend.CopyBlocks.ranges]) h.place.inRow.1
    outRow := block (r := (b.outRow, 32 * count m (c.tx + 32)))
      (by simp [Spend.CopyBlocks.ranges]) h.place.outRow.1
    slotsIn := h.fixed.ins
    slotsOut := h.fixed.outs
    input := h.input
    output := h.output
    rows := h.rows
    version := h.version
    lockTime := by
      rw [show c.work + 56 = c.sp + 128 from BitVec.add_assoc _ _ _]
      exact h.lockTime
    firstIn := by
      rw [show c.work + 8 = c.sp + 80 from BitVec.add_assoc _ _ _]
      exact h.ins
    lenIn := by
      rw [show c.work + 16 = c.sp + 88 from BitVec.add_assoc _ _ _]
      exact h.numIn
    firstOut := by
      rw [show c.work + 32 = c.sp + 104 from BitVec.add_assoc _ _ _]
      exact h.outs
    lenOut := by
      rw [show c.work + 40 = c.sp + 112 from BitVec.add_assoc _ _ _]
      exact h.numOut
    script := h.caller frame src.own
    bytes := fun i hi => (h.calm.byte (src.own.2 i hi)).trans (src.bytes i hi)
    lock := fun j hj => h.caller frame (src.env.tx.lock j hj)
    same := fun j hj i hi => h.calm.byte ((src.env.tx.lock j hj).2 i hi)
    valid := src.valid
    regular := src.regular }

private theorem At.lined (h : At p H S c code method ptr m b mid heap)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length) :
    Aligned heap c.work := by
  have shared := h.worked src frame
  have even := h.place.aligned
  have ins : b.ins.toNat % 8 = 0 := h.place.insAligned
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · change c.sp.toNat % 8 = 0 at even
    rw [Call.work, BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  · rw [show c.work + 8 = c.sp + 80 from BitVec.add_assoc _ _ _, h.ins]
    split
    · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    exact ins
  · rw [show c.work + 32 = c.sp + 104 from BitVec.add_assoc _ _ _, h.outs]
    exact h.place.outsAligned
  · rw [show entry heap (c.work + 8) j = _ from shared.entry_in hj]
    exact row_aligned h.place.inAligned (by decide)
  rw [show entry heap (c.work + 32) j = _ from shared.entry_out hj]
  exact row_aligned h.place.outAligned (by decide)

/-- After the edits the copy is the transaction that the legacy hash signs. -/
theorem Ready.work (ready : Ready p H S c method ptr
      (word (removeCodeSeparators code).length) cap m b s)
    (src : Source p H S c code method ptr m) (frame : Frame p H S c code.length)
    (signed : Signed (c.copy b m) s.mem c.index ptr (word (removeCodeSeparators code).length)
      c.thread method t) :
    Work p H S c (Spend.LegacySigning.modified (Spend.TxRead.body m c.tx) c.index src.script
      method.toUInt32) t.mem :=
  have h := ready.at_ src frame signed
  have shared := h.worked src frame
  have few := src.short
  have small := src.env.sized.short
  have size := Spend.SerializerSize.modified (body := Spend.TxRead.body m c.tx) (index := c.index)
    (code := src.script) (hashType := method.toUInt32)
  have length : src.script.code.val.length = (removeCodeSeparators code).length := rfl
  ⟨shared.body, shared.spans, h.lined src frame, shared.full src.env.sized.full, by omega⟩

end BtcLean.Impl.ISA.RV64.Legacy
