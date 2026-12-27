import BtcLean.Impl.ISA.RV64.ProgramAgree
import BtcLean.Impl.ISA.RV64.ProgramBase
import BtcLean.Impl.ISA.RV64.ScriptHashAgree

/-!
  # Execute after NewEngine for version zero on btcd for RV64

  These lemmas hold for each list of spent outputs that NewEngine returns, with
  or without a fetcher.

  Checked claims:
  * The engine that NewEngine returns fits the premises of Execute.
  * Execute on this engine answers as the Script rule, for every witness of a
    signature and a key of at most 520 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (aligned_kept)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {S V E : Service} {m : Memory} {r : Nat → Word} {depth e fee e' fee' k v i n : Nat}
  {old ra wit wcap vm pair main alt sigPtr keyPtr q len most : Word} {digest sig key : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {sigCap keyCap : Nat}
  {op : UInt8} {items : Nat} {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i
    n 0}

/-- NewEngine leaves the inputs of Execute alone. -/
theorem ProgramBase.frame
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap
      at_ digest flags ctx)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 0 (r 10 + 2)
      (word digest.length) (r 12 + -2) q len most s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x) :
    GoFrame p H ⟨base old, depth, 392⟩ (r 27) I m s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have same (x : Word) (input : I x) : s.mem x = m x := by
    obtain ⟨alive, away⟩ := h.inputs x input
    refine ScriptHash.byte_of_read (data.kept x 1 ⟨by have := x.isLt; omega, fun j hj => ?_⟩
      (ScriptHash.at_byte away))
    obtain rfl : j = 0 := by omega
    simpa using alive
  exact
    { w.frame with
      guard := ⟨w.frame.guard.1, w.frame.guard.2.1, h.images.guard.1.mono fun _ x => x.live⟩
      bound := by
        have eq := Taproot.read_kept (P := I) same (h.images.guard.1.mono fun _ x => x.live)
        rw [← eq]
        exact w.frame.bound
      mark := by
        have eq := Taproot.read_kept (P := I) same (h.images.guard.1.mono fun _ x => x.live)
        rw [← eq]
        exact w.frame.mark
      off := fun x input => w.frame.off x (wide x input)
      same := same
      safe := fun x input => w.frame.safe x (wide x input) }

/-- The engine holds what OP_CHECKSIG reads. -/
theorem ProgramBase.signInputs
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap
      at_ digest flags ctx)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 0 (r 10 + 2)
      (word digest.length) (r 12 + -2) q len most s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x) :
    ScriptHash.SignInputs p V J old vm (r 13) flags ctx s.mem s.mem true := by
  have same := (h.frame ok w wide).same
  have args := ok.arguments
  have zeros := ok.zeros
  have found := ok.found
  have size := h.hash
  have range := h.range
  have total : (0 :: op :: digest).length = 2 + op.toNat := by
    simp only [List.length_cons, h.hash]
    omega
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    args.1.trans (by rw [h.mask]; rfl)
  have keep (x : Word) (far : OpCheckSig.Far p I old x) : s.mem x = m x := same x far.live
  exact {
    flags := word_
    copied := fun j => (args.2.2.2.2.2 j).trans (Spend.TxRead.Spans.keep keep
      (h.spans.header.field (8 * j.val) 8 (by omega))).symm
    index := args.2.1.trans (at_.index.trans (by rw [index]))
    cache := by
      rw [show readLE s.mem (vm + word 88) 8 = r 16 from args.2.2.1]
      exact h.caches.1.now (fun x far => ⟨far.read, wide x far.live, far.away⟩) keep
    route := ⟨⟨fun zero => by
        have span := h.script.1.1
        have eq := congrArg BitVec.toNat (found.2.1.symm.trans zero)
        rw [BitVec.toNat_add, show (2 : Word).toNat = 2 from rfl] at eq
        change _ = 0 at eq
        omega, found.1, fun zero => h.caches.2 (args.2.2.2.1.symm.trans zero)⟩,
      zeros.2.2.2.2.2.1⟩
    spans := (h.spans.kept keep).widen wide
    aligned := aligned_kept h.aligned keep h.spans
    sized := h.sized.kept keep h.spans
    body := (h.spans.body keep).trans h.body
    valid := valid }

/-- The engine of the constructor fits the premises of Execute. -/
theorem ProgramBase.opened
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap
      at_ digest flags ctx)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 0 (r 10 + 2)
      (word digest.length) (r 12 + -2) q len most s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (own : ∀ x, Inner pair 48 x → J x) (cached : writerAssert.Cached p H s.mem) :
    ProgramOpened p (Responds respond) H J S V E s.mem old (r 27) vm pair main (r 10) (r 12)
      (r 10 + 2) (r 12 + -2) wit wcap (r 13) depth e e' fee' k v op
      items digest flags ctx := by
  have frame := h.frame ok w wide
  have same := frame.same
  have inputs := h.signInputs index valid ok w wide
  have args := ok.arguments
  have zeros := ok.zeros
  have headers := ok.headers
  have found := ok.found
  have fresh := ok.fresh
  have push := ok.pushFields
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  have width : readLE s.mem (vm + word 400) 8 = word op.toNat :=
    found.2.2.1.trans (by rw [h.hash])
  have size := h.hash
  have range := h.range
  have total : (0 :: op :: digest).length = 2 + op.toNat := by
    simp only [List.length_cons, h.hash]
    omega
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    args.1.trans (by rw [h.mask]; rfl)
  have listed := headers.1
  simp only [NewEngine.SliceAt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] at listed
  have cells : Span (roots live vm pair) vm 440 := data.engine.protectedSpan.mono fun _ => .inl
  -- The witness of the checked input.
  have keep (x : Word) (far : OpCheckSig.Far p I old x) : s.mem x = m x := same x far.live
  have inside : i < count m (r 13 + 8) := by
    rw [index]
    rwa [← h.body, Spend.TxRead.body_inputs] at valid
  have row : entry s.mem (r 13 + 8) i = entry m (r 13 + 8) i := by
    have ptr : readLE s.mem (r 13 + 8) 8 = readLE m (r 13 + 8) 8 :=
      Spend.TxRead.Spans.keep keep (h.spans.header.field 8 8 (by decide))
    rw [entry, entry, ptr]
    exact Spend.TxRead.Spans.keep keep (h.spans.ins.field (8 * i) 8 (by omega))
  have field (off : Nat) (fits : off + 8 ≤ 96) : readLE s.mem (entry m (r 13 + 8) i + word off) 8 =
      readLE m (entry m (r 13 + 8) i + word off) 8 :=
    Spend.TxRead.Spans.keep keep ((h.spans.input i inside).field off 8 fits)
  exact {
    world := w
    deep := h.deep
    aligned := ⟨data.engine.2.2.1, items.2.2.1⟩
    apart := items.apart cells
    tools := h.tools.after frame wide
    handlers := h.handlers.after frame wide
    verify := h.verify.after frame wide
    dup := h.dup.move wide same
    program := h.program.carry wide same
    serves := h.serves.now (fun x mem => ⟨mem.1, wide x mem.2⟩) fun x mem => same x mem.2
    images := h.images.later frame wide
    depths := h.depths
    locking :=
      { h.lockAt with
        backing := h.script.1.mono wide
        contents := fun j hj => (same _ (h.script.1.2 j hj)).trans (h.lockAt.contents j hj) }
    hash := h.hash
    fields := push
    header := headers.2.2.1
    version := zeros.1
    callback := zeros.2.1
    unmarked := zeros.2.2.2.2.1
    clean := by
      rw [word_]
      generalize flags = f
      cases f
      decide +revert +kernel
    fresh := by
      rw [← h.size.2]
      exact fresh
    counters := ⟨zeros.2.2.1, zeros.2.2.2.1⟩
    listed := ⟨listed.1, listed.2.2⟩
    list := ⟨⟨data.array.1.2.1.1, fun j hj => own _ (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)⟩, data.array.1.2.1⟩
    found := ⟨found.2.1, width, found.2.2.2⟩
    source := by
      refine ⟨(h.script.1.field 2 op.toNat (by omega)).mono wide, h.script.2.field 2 op.toNat
        (by omega),
        fun j hj => ?_⟩
      have at_ : r 10 + 2 + word j = r 10 + word (2 + j) := by
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl
      rw [at_, same _ (h.script.1.2 (2 + j) (by omega)),
        h.lockAt.contents (2 + j) (by omega)]
      congr 1
      simp [Nat.add_comm 2 j]
    held := by
      rw [← index, row, field 64 (by decide), field 72 (by decide), field 80 (by decide)]
      exact h.held
    witness := ⟨h.witness.1.mono wide, h.witness.2⟩
    inputs := inputs
    hashes := by
      rw [show readLE s.mem (vm + word 96) 8 = r 17 from args.2.2.2.1]
      exact h.hashes.now (fun x mem => ⟨mem.1, wide x mem.2⟩) fun x mem => same x mem.2
    amount := (congrArg UInt64.ofBitVec args.2.2.2.2.1).trans h.amount
    cached := cached }

/-- The bits that NewEngine tests, when the P2SH and witness rules are on. -/
theorem ProgramBase.bits
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap
      at_ digest flags ctx) :
    ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0 := by
  have rules := h.rules
  rw [h.mask]
  generalize flags = f at rules
  cases f
  decide +revert +kernel

/-- The locking script holds the program of version zero. -/
theorem ProgramBase.program_found
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap
      at_ digest flags ctx) :
    Script.isPayToScriptHash (0 :: op :: digest) = false ∧
      Script.witnessProgram? (0 :: op :: digest) = some (0, digest) := by
  have range := h.range
  refine ⟨by simp [Script.isPayToScriptHash], ?_⟩
  simp [Script.witnessProgram?, h.hash, range]
  omega

/-- Execute agrees with the Script rule on the engine of NewEngine, for a
signature and a key of at most 520 bytes. -/
theorem agree_builtProgram {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v 0x14 2 m r old ra wit wcap at_
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 0 (r 10 + 2)
      (word digest.length) (r 12 + -2) q len most s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (own : ∀ x, Inner pair 48 x → J x) (cached : writerAssert.Cached p H s.mem)
    (room : programCost H V E fee fee' ≤ H.room s.mem)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x14 :: digest)
    (held : tx.inputWitness i = [sig, key]) (yes : Script.castToBool digest = true)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63) :
    Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
      (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  have opened := h.opened rfl (List.getElem?_eq_some_iff.mp selected).1 ok w wide own cached
  have same := (h.frame ok w wide).same
  have regs : s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm := by
    obtain ⟨-, sp, g, ptr, -⟩ := ok
    exact ⟨sp.trans h.top, g, ptr⟩
  have text (b : Word) (l : List UInt8) (read : Span I b l.length ∧ Span p.readable b l.length ∧
      ∀ i (hi : i < l.length), m (b + word i) = l[i].toBitVec) :
      Span J b l.length ∧ Span p.readable b l.length ∧
        ∀ i (hi : i < l.length), s.mem (b + word i) = l[i].toBitVec :=
    ⟨read.1.mono wide, read.2.1, fun i hi => (same _ (read.1.2 i hi)).trans (read.2.2 i hi)⟩
  have head (off : Nat) (fits : off + 24 ≤ 24 * 2) {x y z : Word}
      (item : NewEngine.SliceAt m (wit + word off) x y z) :
      NewEngine.SliceAt s.mem (wit + word off) x y z := by
    have row := h.witness.1.field off 24 fits
    exact ⟨(Taproot.read_kept same (row.field 0 8 (by decide))).trans item.1,
      (Taproot.read_kept same (row.field 8 8 (by decide))).trans item.2.1,
      (Taproot.read_kept same (row.field 16 8 (by decide))).trans item.2.2⟩
  have first : NewEngine.SliceAt s.mem wit sigPtr (word sig.length) (word sigCap) := by
    simpa [word] using head 0 (by decide) (by simpa [word] using sigItem)
  exact (agree_executeProgram (t := invoke s ra) h.services h.concats
    opened ordered selected spent left right held h.rules.2 yes first (head 24 (by decide) keyItem)
    (text _ _ sigRead) (text _ _ keyRead) sizes caps h.even.2 room rfl rfl regs.1 regs.2.1 regs.2.2
    rfl).bind fun t done => .done ⟨done.1, done.2.1, done.2.2.2.1⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
