import BtcLean.Impl.ISA.Spend.BodyHeld
import BtcLean.Impl.ISA.Spend.BodySized

/-!
  # The example transaction with a witness

  The records of the example transaction have empty witness slices. A witness
  changes only the 24 bytes of the slice in the record of the selected input.
  Nothing else in the walk over the transaction reads these bytes.

  Checked claims:
  * With a witness, the memory still decodes to the same transaction.
  * All its parts still have their ranges, their alignment and their sizes.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Full Aligned count entry)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The addresses of the witness slice of the selected input. -/
def Slice (a : Nat) : Prop := 0x4040 ≤ a ∧ a < 0x4058

/-- A range that misses the slice. -/
def Misses (a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x4040 ∨ 0x4058 ≤ a.toNat)

variable {P : Word → Prop} {m heap : Memory} {base a : Word} {i j n off : Nat} {body : TxBody}

private theorem Misses.span (h : Misses a n) : Span (fun x : Word => ¬Slice x.toNat) a n := by
  refine ⟨h.1, fun k hk => ?_⟩
  have := h.2
  have := h.1
  unfold Slice
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem Misses.read (h : Misses a n) (same : ∀ x : Word, ¬Slice x.toNat → heap x = m x) :
    readLE heap a n = readLE m a n :=
  Spans.keep (P := fun x : Word => ¬Slice x.toNat) same h.span

private theorem Misses.bytes {len : Word} (h : Misses a len.toNat)
    (same : ∀ x : Word, ¬Slice x.toNat → heap x = m x) :
    ShaReply.argument heap a len = ShaReply.argument m a len := by
  unfold ShaReply.argument
  congr 1
  funext k
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 k k.isLt))

private theorem Misses.part (h : Misses a n) (fits : off + j ≤ n) : Misses (a + word off) j := by
  unfold Misses at h ⊢
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The fields of the records outside the witness slices, and the scripts. -/
private theorem fields (seen : BodyAt m base i body)
    (small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000) :
    (∀ j < count m (base + 8), Misses (entry m (base + 8) j) 64 ∧
      Misses (entry m (base + 8) j + 88) 8 ∧
      Misses (readLE m (entry m (base + 8) j + 40) 8) (count m (entry m (base + 8) j + 40))) ∧
    ∀ j < count m (base + 32), Misses (entry m (base + 32) j) 32 ∧
      Misses (readLE m (entry m (base + 32) j + 8) 8) (count m (entry m (base + 32) j + 8)) := by
  obtain ⟨⟨ins, outs⟩, input, output⟩ := seen.tables
  obtain ⟨unlock, lock⟩ := seen.sizes
  refine ⟨fun j lt => ?_, fun j lt => ?_⟩
  · rw [ins] at lt
    have place := seen.input_place j lt
    have script := seen.unlock_place small j lt
    rw [input j lt, (unlock j lt).1, (unlock j lt).2.1]
    unfold Misses
    rw [BitVec.toNat_add, show (88 : Word).toNat = 88 from rfl]
    omega
  rw [outs] at lt
  have place := seen.output_place j lt
  have script := seen.lock_place j lt
  rw [output j lt, (lock j lt).1, (lock j lt).2.1]
  unfold Misses
  omega

/-- The tables of the pointers. -/
private theorem pointers (seen : BodyAt m base i body) :
    (∀ j < count m (base + 8), Misses (readLE m (base + 8) 8 + word (8 * j)) 8) ∧
      ∀ j < count m (base + 32), Misses (readLE m (base + 32) 8 + word (8 * j)) 8 := by
  obtain ⟨⟨ins, outs⟩, -, -⟩ := seen.tables
  have few := seen.limits.inputs
  have some' := seen.limits.outputs
  refine ⟨fun j lt => ?_, fun j lt => ?_⟩
  · rw [ins] at lt
    rw [seen.ins.1]
    unfold Misses
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, show (0x1000000 : Word).toNat = 0x1000000
      from rfl]
    omega
  rw [outs] at lt
  rw [seen.outs.1]
  unfold Misses
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, show (0x2000000 : Word).toNat = 0x2000000
    from rfl]
  omega

/-- The walk over the transaction gives the same results in a memory that differs
only in the witness slice of the selected input. -/
theorem BodyAt.sliced (seen : BodyAt m base i body)
    (small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000)
    (same : ∀ x : Word, ¬Slice x.toNat → heap x = m x) (away : Misses base 64)
    (lined : base.toNat % 8 = 0) (span : Span P base 64)
    (all : ∀ x : Word, Held x.toNat → P x) :
    Spans P heap base ∧ Aligned heap base ∧ Full heap base ∧ TxRead.body heap base = body ∧
      (count heap (base + 8) = body.inputs.val.length ∧ entry heap (base + 8) i = 0x4000) := by
  have old := seen.spans small span all
  have even := seen.aligned lined
  have full := seen.full
  have head (off : Nat) (fits : off + 8 ≤ 64) :
      readLE heap (base + word off) 8 = readLE m (base + word off) 8 :=
    (away.part fits).read same
  have ip : readLE heap (base + 8) 8 = readLE m (base + 8) 8 := head 8 (by decide)
  have op : readLE heap (base + 32) 8 = readLE m (base + 32) 8 := head 32 (by decide)
  have ic : count heap (base + 8) = count m (base + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (head 16 (by decide))
  have oc : count heap (base + 32) = count m (base + 32) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (head 40 (by decide))
  obtain ⟨slotsIn, slotsOut⟩ := pointers seen
  obtain ⟨rowsIn, rowsOut⟩ := fields seen small
  have ie : ∀ j < count m (base + 8), entry heap (base + 8) j = entry m (base + 8) j :=
    fun j lt => by rw [entry, entry, ip]; exact (slotsIn j lt).read same
  have oe : ∀ j < count m (base + 32), entry heap (base + 32) j = entry m (base + 32) j :=
    fun j lt => by rw [entry, entry, op]; exact (slotsOut j lt).read same
  have inner {j : Nat} (lt : j < count m (base + 8)) (off n : Nat) (fits : off + n ≤ 64) :
      readLE heap (entry m (base + 8) j + word off) n =
        readLE m (entry m (base + 8) j + word off) n := ((rowsIn j lt).1.part fits).read same
  have outer {j : Nat} (lt : j < count m (base + 32)) (off n : Nat) (fits : off + n ≤ 32) :
      readLE heap (entry m (base + 32) j + word off) n =
        readLE m (entry m (base + 32) j + word off) n := ((rowsOut j lt).1.part fits).read same
  have iu {j : Nat} (lt : j < count m (base + 8)) :
      count heap (entry m (base + 8) j + 40) = count m (entry m (base + 8) j + 40) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (inner lt 48 8 (by decide))
  have ou {j : Nat} (lt : j < count m (base + 32)) :
      count heap (entry m (base + 32) j + 8) = count m (entry m (base + 32) j + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (outer lt 16 8 (by decide))
  have ia {j : Nat} (lt : j < count m (base + 8)) :
      readLE heap (entry m (base + 8) j + 40) 8 = readLE m (entry m (base + 8) j + 40) 8 :=
    inner lt 40 8 (by decide)
  have oa {j : Nat} (lt : j < count m (base + 32)) :
      readLE heap (entry m (base + 32) j + 8) 8 = readLE m (entry m (base + 32) j + 8) 8 :=
    outer lt 8 8 (by decide)
  refine ⟨⟨span, ?_, ?_, fun j lt => ?_, fun j lt => ?_, fun j lt => ?_, fun j lt => ?_⟩,
    ⟨lined, ?_, ?_, fun j lt => ?_, fun j lt => ?_⟩, ⟨fun j lt => ?_, fun j lt => ?_⟩, ?_, ?_, ?_⟩
  · rw [ip, ic]; exact old.ins
  · rw [op, oc]; exact old.outs
  · rw [ic] at lt; rw [ie j lt]; exact old.input j lt
  · rw [oc] at lt; rw [oe j lt]; exact old.output j lt
  · rw [ic] at lt; rw [ie j lt, ia lt, iu lt]; exact old.unlock j lt
  · rw [oc] at lt; rw [oe j lt, oa lt, ou lt]; exact old.lock j lt
  · rw [ip]; exact even.ins
  · rw [op]; exact even.outs
  · rw [ic] at lt; rw [ie j lt]; exact even.input j lt
  · rw [oc] at lt; rw [oe j lt]; exact even.output j lt
  · rw [ic] at lt
    rw [ie j lt, iu lt, show readLE heap (entry m (base + 8) j + 56) 8 = _ from
      inner lt 56 8 (by decide)]
    exact full.unlock j lt
  · rw [oc] at lt
    rw [oe j lt, ou lt, show readLE heap (entry m (base + 32) j + 24) 8 = _ from
      outer lt 24 8 (by decide)]
    exact full.lock j lt
  · refine Eq.trans ?_ (TxRead.readBody seen)
    have version : readLE heap base 8 = readLE m base 8 := by
      simpa [word] using head 0 (by decide)
    have lock : readLE heap (base + 56) 8 = readLE m (base + 56) 8 := head 56 (by decide)
    have ins : TxRead.table heap (base + 8) TxRead.input =
        TxRead.table m (base + 8) TxRead.input := by
      refine TxRead.table_congr ic fun j lt => ?_
      rw [ie j lt]
      have id : ShaReply.argument heap (entry m (base + 8) j) 32 =
          ShaReply.argument m (entry m (base + 8) j) 32 := by
        refine Misses.bytes ?_ same
        have := (rowsIn j lt).1.part (off := 0) (j := 32) (by decide)
        rwa [show entry m (base + 8) j + word 0 = entry m (base + 8) j from BitVec.add_zero _]
          at this
      have vout : readLE heap (entry m (base + 8) j + 32) 4 =
          readLE m (entry m (base + 8) j + 32) 4 := inner lt 32 4 (by decide)
      have seq : readLE heap (entry m (base + 8) j + 88) 4 =
          readLE m (entry m (base + 8) j + 88) 4 := by
        refine Misses.read ?_ same
        have := (rowsIn j lt).2.1.part (off := 0) (j := 4) (by decide)
        rwa [show entry m (base + 8) j + 88 + word 0 = entry m (base + 8) j + 88 from
          BitVec.add_zero _] at this
      have code : TxRead.slice heap (entry m (base + 8) j + 40) =
          TxRead.slice m (entry m (base + 8) j + 40) := by
        rw [TxRead.slice, TxRead.slice, ia lt, show readLE heap (entry m (base + 8) j + 40 + 8) 8 =
          readLE m (entry m (base + 8) j + 40 + 8) 8 by
            rw [BitVec.add_assoc]; exact inner lt 48 8 (by decide)]
        exact (rowsIn j lt).2.2.bytes same
      unfold TxRead.input TxRead.script
      simp only [id, vout, seq, code]
    have outs : TxRead.table heap (base + 32) TxRead.output =
        TxRead.table m (base + 32) TxRead.output := by
      refine TxRead.table_congr oc fun j lt => ?_
      rw [oe j lt]
      have value : readLE heap (entry m (base + 32) j) 8 = readLE m (entry m (base + 32) j) 8 := by
        simpa [word] using outer lt 0 8 (by decide)
      have code : TxRead.slice heap (entry m (base + 32) j + 8) =
          TxRead.slice m (entry m (base + 32) j + 8) := by
        rw [TxRead.slice, TxRead.slice, oa lt, show readLE heap (entry m (base + 32) j + 8 + 8) 8 =
          readLE m (entry m (base + 32) j + 8 + 8) 8 by
            rw [BitVec.add_assoc]; exact outer lt 16 8 (by decide)]
        exact (rowsOut j lt).2.bytes same
      unfold TxRead.output TxRead.script
      simp only [value, code]
    unfold TxRead.body
    rw [version, lock, ins, outs]
  · rw [ic]; exact seen.tables.1.1
  · obtain ⟨⟨ins, -⟩, input, -⟩ := seen.tables
    rw [ie i (by rw [ins]; exact seen.valid), input i seen.valid, inputPtr, ite_eq_left rfl]

end BtcLean.Impl.ISA.Spend.TxFixture
