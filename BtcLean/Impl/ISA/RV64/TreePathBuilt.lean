import BtcLean.Impl.ISA.RV64.KeyPathCopied
import BtcLean.Impl.ISA.RV64.TapBuilt
import BtcLean.Impl.ISA.RV64.TreePathBase

/-!
  # The engine for a Taproot script path on btcd for RV64

  NewEngine returned an engine with some table of spent outputs. The script
  path does not read this table before the script runs.

  Checked claims:
  * The engine fits the premises of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (BuiltWith)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth below e fee most more i c : Nat}
  {old ra wit vm pair main alt q len cap : Word} {witness inputs : List (List UInt8)}
  {key control script : List UInt8} {flags : Script.Flags} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i c 0}

/-- The engine holds the transaction and finds the witness of its input. -/
private theorem looked
    (h : TreeBase p live I respond H depth below e fee most more m r old ra wit at_ flags witness
      inputs key control script)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth)
    (same : ∀ x, I x → s.mem x = m x) (wide : ∀ x, I x → J x) :
    Looked p J vm wit i witness.length s.mem := by
  have fields := ok.arguments
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have both : ∀ x, p.readable x ∧ I x → s.mem x = m x := fun x at_ => same x at_.2
  have header : TxRead.SameHeader s.mem (r 13) (vm + 8) := fun j => by
    rw [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 (8 * j.val) = word (8 + 8 * j.val) from
      (BitVec.ofNat_add 8 (8 * j.val)).symm]
    exact (fields.2.2.2.2.2 j).trans (TxRead.Spans.keep both
      (h.tx.header.field (8 * j.val) 8 (by omega))).symm
  have tx := (h.tx.kept both).mono (Q := fun x => p.readable x ∧ Head J vm x)
    fun x at_ => ⟨at_.1, .inl (wide x at_.2)⟩
  have cell : Span p.readable (vm + 8) 64 := by
    simpa [word] using w.engine.read.field 8 64 (by decide)
  have lined : (vm + 8).toNat % 8 = 0 := by
    have := data.engine.2.2.1
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    omega
  have first : readLE s.mem (vm + 8 + 8) 8 = readLE s.mem (r 13 + 8) 8 := header 1
  have number : TxRead.count s.mem (vm + 8 + 8) = TxRead.count m (r 13 + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc (vm + 8), BitVec.add_assoc (r 13)]
    exact congrArg BitVec.toNat ((header 2).trans
      (TxRead.Spans.keep both (h.tx.header.field 16 8 (by decide))))
  have row : TxRead.entry s.mem (vm + 8 + 8) i = TxRead.entry m (r 13 + 8) i := by
    refine Eq.trans ?_ (entry_kept both h.tx h.index.2)
    rw [TxRead.entry, TxRead.entry, first]
  have record := h.tx.input _ h.index.2
  refine ⟨header.spans tx ⟨cell.1, fun j hj => ⟨cell.2 j hj, .inr ?_⟩⟩,
    header.aligned (Taproot.lined_kept h.lined h.tx both) lined,
    ⟨fields.2.1.trans h.index.1, by rw [number]; exact h.index.2⟩, ?_, ?_⟩
  · rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  · rw [row]
    exact (TxRead.Spans.keep both (record.field 72 8 (by decide))).trans h.table.1
  rw [row]
  exact (TxRead.Spans.keep both (record.field 64 8 (by decide))).trans h.table.2

/-- The engine points to the output key in the locking script. -/
private theorem output
    (h : TreeBase p live I respond H depth below e fee most more m r old ra wit at_ flags witness
      inputs key control script)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (same : ∀ x, I x → s.mem x = m x) (wide : ∀ x, I x → J x) :
    SliceAt (fun x => p.readable x ∧ J x) s.mem (vm + 392) key := by
  have found := ok.found
  have size := h.size
  have total : (0x51 :: 0x20 :: key).length = 34 := by simp [size]
  have room : 34 ≤ (r 12).toNat := by simpa [size] using h.lockAt.fits
  have at_ (j : Nat) : r 10 + 2 + word j = r 10 + word (2 + j) := by
    rw [show word (2 + j) = 2 + word j from BitVec.ofNat_add 2 j, BitVec.add_assoc]
  have both : Span (fun x => p.readable x ∧ J x) (r 10) 34 :=
    ⟨h.locks.1, fun j hj => ⟨h.locks.2 j hj, wide _ (h.script.2 j (hj.trans_eq total.symm))⟩⟩
  have cap : readLE s.mem (vm + 392 + 16) 8 = r 12 + -2 := by
    rw [BitVec.add_assoc]
    exact found.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, size]
    exact found.2.2.1
  · have limit := h.lockAt.limit
    rw [cap, size, BitVec.toNat_add, show (-2 : Word).toNat = 18446744073709551614 from rfl]
    omega
  · rw [found.2.1, size]
    exact both.field 2 32 (by decide)
  rw [found.2.1]
  refine ShaReply.reads rfl (by rw [size]; decide) fun j hj => ?_
  have lt : 2 + j < (0x51 :: 0x20 :: key).length := by rw [total]; omega
  rw [at_, same _ (h.script.2 (2 + j) lt), h.lockAt.contents (2 + j) lt]
  simp [Nat.add_comm 2 j]

/-- The engine of the constructor fits the premises of Execute. -/
theorem TreeBase.opened
    (h : TreeBase p live I respond H depth below e fee most more m r old ra wit at_ flags witness
      inputs key control script)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (cached : writerAssert.Cached p H s.mem) (present : r 10 + 2 ≠ 0) :
    TreeOpened p (Responds respond) H J s.mem old (r 27) vm pair main (r 10) (r 12) wit depth depth
      e fee most more i witness inputs key control script := by
  have frame := h.frame ok w wide
  have same := frame.same
  have both : ∀ x, p.readable x ∧ I x → s.mem x = m x := fun x at_ => same x at_.2
  have sub : ∀ x, p.readable x ∧ I x → p.readable x ∧ J x := fun x at_ => ⟨at_.1, wide x at_.2⟩
  have found := ok.found
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    ok.arguments.1.trans (by rw [h.mask]; rfl)
  have field (j : Nat) (hj : j < witness.length) (off : Nat) (fits : off + 8 ≤ 24) :
      readLE s.mem (wit + word (24 * j) + word off) 8 =
        readLE m (wit + word (24 * j) + word off) 8 := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact TxRead.Spans.keep both (h.rows.field (24 * j + off) 8 (by omega))
  exact {
    h.toTapBase.opened ok w wide cached present with
    deep := h.deep
    build := h.build.carry wide same (by have := h.deep; omega)
    tree := treeCarry h.tree wide same
    vector := constantCarry h.vector wide same
    leaf := h.leaf.carry wide same
    policy := by
      rw [word_]
      generalize flags = f
      cases f
      decide +revert +kernel
    look := looked h ok w same wide
    output := output h ok same wide
    items := fun j hj => (h.items j hj).moved both sub
      (by simpa [word] using field j hj 0 (by decide)) (field j hj 8 (by decide))
      (field j hj 16 (by decide))
    sizes := fun j hj => by
      rw [show readLE s.mem (wit + word (24 * j) + 16) 8 = _ from field j hj 16 (by decide)]
      exact h.sizes j hj
    split := h.split
    small := h.small
    short := h.short }

end BtcLean.Impl.ISA.RV64.WitnessTree
