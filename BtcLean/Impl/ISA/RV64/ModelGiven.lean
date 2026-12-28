import BtcLean.Impl.ISA.RV64.LoopGiven
import BtcLean.Impl.ISA.RV64.ModelCode
import BtcLean.Impl.ISA.RV64.ModelStack
import BtcLean.Impl.ISA.RV64.ModelTx

/-!
  # The inputs of btcd's script loop in the example on RV64

  Checked claims:
  * The engine of the example holds the transaction, the index of the input and
    the list of the two scripts.
  * With the code and the tables, these are all facts about the inputs that the
    loop needs.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop (Place ScriptAt)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Loop (LoopGiven)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned SameHeader Sized Spans count entry)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {b : Board} {k n i : Nat} {a : Word} {bytes : List UInt8} {ctx : SpendContext}

/-- The scene as inputs of the loop. -/
theorem given_granted {x : Word} (h : given x) : granted x ∧ b.memory x = b.scene.start x :=
  ⟨.inl h, memory_same h⟩

/-- A range of the scene. -/
theorem given_seen (h : Span given a n) : Span (Seen permissions granted) a n :=
  h.mono fun _ h => ⟨given_readable h, .inl h⟩

private theorem text (l : b.scene.Fits) (high : 0x9000 ≤ a.toNat)
    (low : a.toNat + bytes.length ≤ 0xf000)
    (contents : ∀ j (hj : j < bytes.length), Spend.TxFixture.memory b.scene.body b.scene.index
      b.scene.input b.scene.sig b.scene.pk segments (a + word j) = bytes[j].toBitVec) :
    Span (Seen permissions granted) a bytes.length ∧
      ∀ j (hj : j < bytes.length), b.memory (a + word j) = bytes[j].toBitVec := by
  have held : Span given a bytes.length := Low.held (.inl (by omega))
  refine ⟨given_seen held, fun j lt => ?_⟩
  have at_ : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [memory_same (held.2 j lt), start_plain l (by omega) (by
    unfold Spend.TxFixture.Slice
    omega), Scene.plain, ite_eq_left (by omega)]
  exact contents j lt

/-- The two scripts are in the list of the engine. -/
theorem listed (l : b.scene.Fits) (k : Nat) (lt : k < 2) :
    ScriptAt permissions granted b.memory (spot 55) k (b.pair k).2.1 (b.pair k).2.2
      (b.pair k).1 := by
  have one := l.sig
  have two := l.pk
  have record (k : Nat) (lt : k < 2) :
      Span (Seen permissions granted) (spot 55 + word (24 * k)) 24 := by
    have at_ : (spot 55 + word (24 * k)).toNat = 0x40001b8 + 24 * k := by
      rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
      omega
    exact reach (by omega) fun x lo hi => .inr (.inl (by omega))
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · exact {
      lined := by decide
      record := ⟨record 0 lt, memory_word (k := 55) (by decide),
        memory_word (k := 56) (by decide), memory_word (k := 57) (by decide)⟩
      size := ⟨le_rfl, by change b.scene.sig.length < _; omega,
        by change b.scene.sig.length < _; omega⟩
      code := text (a := 0xc000) (bytes := b.scene.sig) l (by decide)
        (by change 0xc000 + _ ≤ _; omega) (Spend.SplitFixture.unlockingWith (loader l).front) }
  exact {
    lined := by decide
    record := ⟨record 1 lt, memory_word (k := 58) (by decide), memory_word (k := 59) (by decide),
      memory_word (k := 60) (by decide)⟩
    size := ⟨le_rfl, by change b.scene.pk.length < _; omega,
      by change b.scene.pk.length < _; omega⟩
    code := text (a := 0x9000) (bytes := b.scene.pk) l (by decide)
      (by change 0x9000 + _ ≤ _; omega) (Spend.SplitFixture.lockingWith (loader l).front) }

/-- The engine holds the header of the transaction. -/
theorem header_moved (l : b.scene.Fits) : SameHeader b.memory 0x2000 (spot 0 + 8) := fun k => by
  have lt := k.isLt
  have one := (transaction l).1.header.field (8 * k.val) 8 (by omega)
  refine Eq.trans ?_ (Spend.TxRead.Spans.keep (fun _ h => memory_same h) one).symm
  rw [show spot 0 + 8 + BitVec.ofNat 64 (8 * k.val) = spot 0 + word (8 * (k.val + 1)) by
    rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      Nat.mul_succ, Nat.add_comm 8], memory_word (by omega), Board.word,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

/-- The transaction in the engine. -/
theorem transaction_moved (l : b.scene.Fits) :
    Spans (Seen permissions granted) b.memory (spot 0 + 8) ∧ Aligned b.memory (spot 0 + 8) ∧
      Sized b.memory (spot 0 + 8) ∧
      Spend.TxRead.body b.memory (spot 0 + 8) = b.scene.body ∧
      count b.memory (spot 0 + 8 + 8) = b.scene.body.inputs.val.length ∧
        entry b.memory (spot 0 + 8 + 8) b.scene.index = 0x4000 := by
  have same (x : Word) (h : given x) : b.memory x = b.scene.start x := memory_same h
  obtain ⟨spans, lined, sized, body, many, place⟩ := transaction l
  have moved := header_moved l
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have ptr : readLE b.memory (spot 0 + 8 + 8) 8 = readLE b.scene.start (0x2000 + 8) 8 :=
    (by simpa [BitVec.add_assoc] using moved 1 : readLE b.memory (spot 0 + 8 + 8) 8 =
      readLE b.memory (0x2000 + 8) 8).trans
        (Spend.TxRead.Spans.keep same (spans.header.field 8 8 (by decide)))
  have total : Spend.TxRead.body b.memory (spot 0 + 8) = b.scene.body :=
    moved.body.trans ((spans.body same).trans body)
  refine ⟨moved.spans (Legacy.spans_mono (fun _ h => ⟨given_readable h, .inl h⟩) (spans.kept same))
      (reach (by decide) fun x lo hi => .inr (.inr (.inl ?_))),
    moved.aligned (Legacy.aligned_after same spans lined) (by decide),
    moved.sized (sized.kept same spans), total, ?_, ?_⟩
  · have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
    omega
  · have := congrArg (fun t => t.inputs.val.length) total
    simpa only [Spend.TxRead.body, Spend.TxRead.table_length] using this
  rw [← place, entry, entry, ptr]
  exact Spend.TxRead.Spans.keep same (spans.ins.field (8 * b.scene.index) 8 (by omega))

/-- Linked code of the scene. -/
theorem linked_granted {t : Word × Array (BitVec 8)}
    (h : Linked permissions given b.scene.start t) : Linked permissions granted b.memory t :=
  WitnessVerify.linkedMore h (fun _ => .inl) fun _ => memory_same

/-- The code, the tables and the transaction for the signature opcodes. -/
theorem check_given (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (index : ctx.index = b.scene.index) :
    CheckGiven permissions b.scene.hashes signing silent ctx (spot 0) b.scene.index granted
      b.memory := by
  obtain ⟨spans, lined, sized, same, many, -⟩ := transaction_moved l
  have L := (loop_image l.based).steady fun _ h => given_granted h
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have own (k : Nat) (low : 8 * k + 8 ≤ 0x80) : Span granted (spot 0 + word (8 * k)) 8 := by
    have at_ : (spot 0 + word (8 * k)).toNat = 0x4000000 + 8 * k := by
      rw [← spot_off, spot_nat (by omega)]
    exact interval (by omega) fun x lo hi => .inr (.inr (.inl (by omega)))
  exact {
    texts := fun t mem => linked_granted (linked l (check_texts t mem))
    datas := fun t mem =>
      have h := constant l (check_datas t mem)
      ⟨h.1, h.2.1.mono fun _ => .inl, fun j lt => (memory_same (h.2.1.2 j lt)).trans (h.2.2 j lt)⟩
    barrier := ⟨given_seen (Low.held (by unfold Low; decide)), L.barrier.2.2⟩
    apart := fun j lt => by
      have at_ : (spot 0).toNat = 0x4000000 := by decide
      have low : btcdRV64Barrier.toNat = 0xa9bd00 := by decide
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    cache := .none signing.bare <| memory_word (k := 11) (by decide)
    index := ⟨memory_word (k := 9) (by decide), index, by rw [many]; exact valid⟩
    tx := spans
    lined := lined
    sized := sized
    body := body.trans same.symm
    slot := given_seen (Low.held (by unfold Low; decide))
    records := given_seen (Low.held (by unfold Low; decide))
    hits := given_seen (Low.held (by unfold Low; decide))
    tables := L.live
    scalar := ⟨⟨L.scalar.1, L.scalar.2.1⟩, L.scalar.2.2⟩
    images := fun F mem x here => by
      rcases List.mem_cons.mp mem with rfl | rest
      · obtain ⟨held, eq⟩ := hash_image l here
        exact ⟨⟨given_readable held, .inl held⟩, (memory_same held).trans eq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl <;> exact False.elim here
    own := ⟨own 9 (by decide), own 11 (by decide)⟩ }

/-- All facts about the inputs of the loop. -/
theorem loop_given (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (index : ctx.index = b.scene.index) {pl : Place} (vm : pl.vm = spot 0)
    (table : pl.table = spot 55 ∧ pl.count = 2) :
    LoopGiven permissions b.scene.hashes signing silent ctx b.scene.index pl b.pair
      (bif b.mark then 1 else 0) granted b.memory where
  image := (loop_image l.based).steady fun _ h => given_granted h
  checks := vm ▸ check_given l body index
  version := by
    rw [vm]
    exact ⟨interval (by decide) fun x lo hi => .inr (.inr (.inl (by
      have at_ : (spot 0 + 80).toNat = 0x4000050 := by decide
      omega))), memory_fixed (bif b.mark then 0x10000 else 0) 80 2 0 rfl
        (by cases b.mark <;> decide) (by decide) (by decide)⟩
  marked := by
    rw [vm]
    exact ⟨interval (by decide) fun x lo hi => .inr (.inr (.inl (by
      have at_ : (spot 0 + 82).toNat = 0x4000052 := by decide
      omega))), memory_fixed (bif b.mark then 0x10000 else 0) 82 1 _ rfl
        (by cases b.mark <;> decide) (by decide) (by decide)⟩
  entry k lt := by
    rw [table.2] at lt
    rw [table.1]
    exact listed l k lt

end BtcLean.Impl.ISA.RV64.Model
