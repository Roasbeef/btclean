import BtcLean.Impl.ISA.Spend.CopiedTx
import BtcLean.Impl.ISA.Spend.SigningEdited
import BtcLean.Impl.ISA.X86.GoNested
import BtcLean.Impl.ISA.X86.LegacyEdits

/-!
  # The edited copy as the callee of calcSignatureHash sees it

  Checked claims:
  * At the hash call the working copy in the frame satisfies the record from
    which both targets derive the signed transaction.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

/-- The working copy that the routine makes of the transaction `tx`. -/
def copyOf (sp : Word) (b : Spend.CopyBlocks) (m : Memory) (tx : Word) : Copy :=
  ⟨sp, b.ins, b.outs, b.inRow, b.outRow, count m (tx + 8), count m (tx + 32)⟩

variable {p : Permissions} {H : GoHeap} {sp g base ret tx ptr capIn : Word} {depth d cost : Nat}
  {I : Word → Prop} {start first mid m : Memory} {l : Fields} {b : Spend.CopyBlocks}
  {index : Nat} {code : Script} {method : UInt8} {version time : BitVec 32} {u : State}

/-- The low half of a word as a smaller load reads it. -/
private theorem half {a a' : Word} {m m' : Memory} {v : BitVec 32}
    (h : readLE m a 4 = v.zeroExtend 64) (h' : readLE m' a' 4 = v.zeroExtend 64) :
    (readLE m a 8).truncate 32 = (readLE m' a' 8).truncate 32 := by
  have low (m : Memory) (a : Word) :
      (readLE m a 8).truncate 32 = (readLE m a 4).truncate 32 := by
    simp only [readLE]
    bv_decide
  rw [low, low, h, h']

/-- The working copy at a call. The copy was made in the memory `first`, and
the edits started in the memory `mid`. -/
theorem worked (h : Working p H sp g depth I start first
      (work (if anyoneCanPay method.toUInt32 then b.ins + word (8 * index) else b.ins) b.outs
        (if anyoneCanPay method.toUInt32 then 1 else word (count first (tx + 8))) capIn
        (word (keptOutputs (copyOf sp b first tx) index method)) (word (count first (tx + 32)))
        version time ++ l) cost (copyOf sp b first tx) u.mem)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth)
    (rows : Rows (copyOf sp b first tx) mid index ptr (word code.code.val.length)
      (isSingle method.toUInt32 && !isNone method.toUInt32)
      (isNone method.toUInt32 || isSingle method.toUInt32) u.mem)
    (copied : Spend.CopiedTx b first mid tx)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ first) first tx)
    (verAt : readLE first tx 4 = version.zeroExtend 64)
    (timeAt : readLE first (tx + 56) 4 = time.zeroExtend 64)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr code.code.val.length)
    (stored : Stored ptr code.code.val first) (valid : index < count first (tx + 8))
    (regular : ¬(isSingle method.toUInt32 = true ∧ count first (tx + 32) ≤ index)) :
    Worked (Reads p H ⟨u.regs 4, d, 48⟩ u.mem) first mid u.mem tx (sp + 64)
      (copyOf sp b first tx) index code method ptr := by
  have k := h.kept
  have fits : 48 ≤ 8 + layout.top := by decide
  have lend {a : Word} {n : Nat} (s : Source p H ⟨sp, depth, layout.top⟩ u.mem a n) :
      Span (Reads p H ⟨u.regs 4, d, 48⟩ u.mem) a n := s.reads.mono fun _ => k.lends at_ deep fits
  have block {r : Word × Nat} (mem : r ∈ blocks (copyOf sp b first tx)) := lend
    (.owned (h.objects.owned r mem))
  have field (off : Nat) (x : Word) (mem : (off, 8, x) ∈ _) := k.holds (off, 8, x) mem
  have at_off (a b : Word) : sp + a + b = sp + (a + b) := BitVec.add_assoc _ _ _
  exact {
    numIn := rfl
    numOut := rfl
    header := (k.lot at_ deep (off := 64) (n := 64) (by decide) (by decide)).reads
    ins := block (r := (b.ins, 8 * count first (tx + 8))) (.head _)
    outs := block (r := (b.outs, 8 * count first (tx + 32))) (.tail _ (.head _))
    inRow := block (r := (b.inRow, 96 * count first (tx + 8))) (.tail _ (.tail _ (.head _)))
    outRow := block (r := (b.outRow, 32 * count first (tx + 32)))
      (.tail _ (.tail _ (.tail _ (.head _))))
    slotsIn := h.slotsIn
    slotsOut := h.slotsOut
    input := copied.input.bytes
    output := copied.output.bytes
    rows := rows
    version := half (k.holds (64, 4, version.zeroExtend 64) (by field_mem)) verAt
    lockTime := by
      rw [at_off]
      exact half (k.holds (120, 4, time.zeroExtend 64) (by field_mem)) timeAt
    firstIn := by
      rw [at_off]
      exact field 72 _ (by field_mem)
    lenIn := by
      rw [at_off]
      exact field 80 _ (by field_mem)
    firstOut := by
      rw [at_off]
      exact field 96 _ (by field_mem)
    lenOut := by
      rw [at_off]
      exact field 104 _ (by field_mem)
    script := lend (k.source source)
    bytes := fun i hi => (k.same source i hi).trans (stored i hi)
    lock := fun j hj => lend (k.source (Reads.source (spans.lock j hj)))
    same := fun j hj i hi => k.same (Reads.source (spans.lock j hj)) i hi
    valid := valid
    regular := regular }

end BtcLean.Impl.ISA.X86.Legacy
