import BtcLean.Impl.ISA.RV64.KeyPathAgree
import BtcLean.Impl.ISA.RV64.KeyPathBase
import BtcLean.Impl.ISA.RV64.KeyPathCopied
import BtcLean.Impl.ISA.RV64.TapBuilt

/-!
  # The engine for a Taproot key spend on btcd for RV64

  NewEngine returned an engine with some table of spent outputs. The arguments
  of the key spend are given in a memory `k` that has this table.

  Checked claims:
  * The engine fits the premises of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner pushCode)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (BuiltWith)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

set_option maxRecDepth 32768

variable {p : Permissions} {live I J K : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m k : Memory} {r : Nat → Word} {depth below e fee most i n : Nat}
  {old ra wit vm pair main alt q len cap : Word} {witness : List (List UInt8)}
  {sig key : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0}

/-- The witness has one item, or it has two and an annex. -/
private theorem count (h : KeyWitness witness sig) : witness.length = 1 ∨
    witness.length = 2 ∧ ∃ a, Script.Taproot.annex? witness = some a := by
  rcases h with rfl | ⟨a, rfl, annex⟩
  · exact .inl rfl
  exact .inr ⟨rfl, a, annex⟩

/-- The arguments that Execute passes on are the arguments of NewEngine. -/
theorem KeyBase.arguments
    (h : KeyBase p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth)
    (args : KeySpend p (Responds respond) H e fee K k (askedWith k r wit q len) ctx witness key sig
      most)
    (table : readLE k (TxRead.entry k (r 13 + 8) ctx.index + 64) 8 = wit)
    (same : ∀ x, K x → s.mem x = k x) (sub : ∀ x, K x → J x) (own : ∀ x, I x → K x) :
    KeySpend p (Responds respond) H e fee (Head J vm) s.mem (passed s.mem vm wit) ctx witness
        key sig most ∧
      readLE s.mem (TxRead.entry s.mem (vm + 8 + 8) ctx.index + 64) 8 = wit := by
  have fields := ok.arguments
  have found := ok.found
  have answer := ok.lookup
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have tx := args.tx
  have both : ∀ x, p.readable x ∧ K x → s.mem x = k x := fun x at_ => same x at_.2
  have some_ : 1 ≤ witness.length := by
    rcases count h.shape with one | ⟨two, -⟩ <;> omega
  have item (off : Nat) (fits : off + 8 ≤ 24) :
      readLE s.mem (wit + word off) 8 = readLE k (wit + word off) 8 :=
    TxRead.Spans.keep both ((h.rows.field off 8 (by omega)).mono fun x at_ => ⟨at_.1, own x at_.2⟩)
  have item0 : readLE s.mem wit 8 = readLE k wit 8 := by simpa [word] using item 0 (by decide)
  have header : TxRead.SameHeader s.mem (r 13) (vm + 8) := fun j => by
    rw [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 (8 * j.val) = word (8 + 8 * j.val) from
      (BitVec.ofNat_add 8 (8 * j.val)).symm]
    exact (fields.2.2.2.2.2 j).trans (data.kept _ _ (h.source.2.2.1.field (8 * j.val) 8 (by omega))
      (h.source.2.2.2.field (8 * j.val) 8 (by omega))).symm
  have moved : KeySpend p (Responds respond) H e fee (Head J vm) s.mem
      (askedWith s.mem r wit q len) ctx witness key sig most := by
    refine args.kept same (fun x at_ => .inl (sub x at_)) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, item0, item 8 (by decide), item 16 (by decide), rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  have cell : Span p.readable (vm + 8) 64 := by
    simpa [word] using w.engine.read.field 8 64 (by decide)
  have lined : (vm + 8).toNat % 8 = 0 := by
    have := data.engine.2.2.1
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    omega
  constructor
  · refine spend_copied moved header ⟨cell.1, fun j hj => ⟨cell.2 j hj, .inr ?_⟩⟩ lined rfl ?_
    · rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have at_ (off : Word) : readLE s.mem off 8 = readLE s.mem off 8 := rfl
    exact ⟨found.2.1, found.2.2.1, found.2.2.2, at_ wit, at_ (wit + 8), at_ (wit + 16),
      fields.2.1, answer.1, answer.2.1, fields.2.2.2.1, fields.2.2.1⟩
  have row : TxRead.entry s.mem (vm + 8 + 8) ctx.index = TxRead.entry k (r 13 + 8) ctx.index := by
    refine Eq.trans ?_ (entry_kept both tx args.index.2)
    rw [TxRead.entry, TxRead.entry]
    exact congrArg (fun a => readLE s.mem (a + word (8 * ctx.index)) 8) (header 1)
  rw [row]
  exact (TxRead.Spans.keep both ((tx.input _ args.index.2).field 64 8 (by decide))).trans table

/-- The engine of the constructor fits the premises of Execute. -/
theorem KeyBase.opened
    (h : KeyBase p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (cached : writerAssert.Cached p H s.mem) (present : r 10 + 2 ≠ 0)
    (keySpend : KeySpend p (Responds respond) H e fee (Head J vm) s.mem (passed s.mem vm wit) ctx
      witness key sig most)
    (table : readLE s.mem (TxRead.entry s.mem (vm + 8 + 8) ctx.index + 64) 8 = wit) :
    KeyOpened p (Responds respond) H J s.mem old (r 27) vm pair main
      (r 10) (r 12) wit depth depth e fee most ctx witness key sig := by
  have frame := h.frame ok w wide
  exact {
    h.toTapBase.opened ok w wide cached present with
    deep := h.deep
    spends := ⟨h.spends.1, h.spends.2.1.mono wide, h.spends.now frame⟩
    build := h.build.carry wide frame.same (by have := h.deep; omega)
    shape := count h.shape
    args := keySpend
    table := table }

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
