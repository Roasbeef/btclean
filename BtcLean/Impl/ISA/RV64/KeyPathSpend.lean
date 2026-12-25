import BtcLean.Impl.ISA.RV64.KeyPathAgree
import BtcLean.Impl.ISA.RV64.KeyPathCopied
import BtcLean.Impl.ISA.RV64.KeyPathEntry
import BtcLean.Impl.ISA.RV64.EngineProgram

/-!
  # A Taproot key spend on btcd for RV64

  Checked claims:
  * NewEngine returns an engine that fits the premises of Execute.
  * NewEngine and Execute together answer as the Script rule, for a witness of
    a signature and at most one annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner pushCode)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

set_option maxRecDepth 32768

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth below e fee most i n : Nat}
  {old ra wit vm pair main alt : Word} {witness : List (List UInt8)} {sig key : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0}

/-- The witness has one item, or it has two and an annex. -/
private theorem count (h : KeyWitness witness sig) : witness.length = 1 ∨
    witness.length = 2 ∧ ∃ a, Script.Taproot.annex? witness = some a := by
  rcases h with rfl | ⟨a, rfl, annex⟩
  · exact .inl rfl
  exact .inr ⟨rfl, a, annex⟩

/-- NewEngine leaves the inputs of Execute alone. -/
theorem KeyEntry.frame
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ret : ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s) :
    GoFrame p H ⟨base old, depth, 392⟩ (r 27) I m s.mem := by
  obtain ⟨w, -, -⟩ := h.later vm pair main alt s ret
  obtain ⟨-, -, -, -, ok⟩ := ret
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have same (x : Word) (input : I x) : s.mem x = m x := by
    obtain ⟨alive, away⟩ := h.inputs x input
    refine ScriptHash.byte_of_read (data.kept x 1 ⟨by have := x.isLt; omega, fun j hj => ?_⟩
      (ScriptHash.at_byte away))
    obtain rfl : j = 0 := by omega
    simpa using alive
  exact
    { w.frame with
      guard := ⟨w.frame.guard.1, w.frame.guard.2.1, h.bound⟩
      bound := by
        rw [← Taproot.read_kept (P := I) same h.bound]
        exact w.frame.bound
      off := fun x input => w.frame.off x (.inl input)
      same := same
      safe := fun x input => w.frame.safe x (.inl input) }

/-- The arguments that Execute passes on are the arguments of NewEngine. -/
theorem KeyEntry.passed
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ret : ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s) :
    KeySpend p (Head (fun x => I x ∨ Inner pair 48 x) vm) s.mem (passed s.mem vm wit) ctx witness
        key sig most ∧
      readLE s.mem (TxRead.entry s.mem (vm + 8 + 8) ctx.index + 64) 8 = wit := by
  obtain ⟨w, -, -⟩ := h.later vm pair main alt s ret
  have same := (h.frame ret).same
  obtain ⟨-, -, -, -, ok⟩ := ret
  have args := ok.arguments
  have found := ok.found
  have nil := ok.lookup
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have tx := h.args.tx
  have both : ∀ x, p.readable x ∧ I x → s.mem x = m x := fun x at_ => same x at_.2
  have some_ : 1 ≤ witness.length := by
    rcases count h.shape with one | ⟨two, -⟩ <;> omega
  have item (off : Nat) (fits : off + 8 ≤ 24) :
      readLE s.mem (wit + word off) 8 = readLE m (wit + word off) 8 :=
    TxRead.Spans.keep both (h.rows.field off 8 (by omega))
  have item0 : readLE s.mem wit 8 = readLE m wit 8 := by simpa [word] using item 0 (by decide)
  have header : TxRead.SameHeader s.mem (r 13) (vm + 8) := fun j => by
    rw [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 (8 * j.val) = word (8 + 8 * j.val) from
      (BitVec.ofNat_add 8 (8 * j.val)).symm]
    exact (args.2.2.2.2.2 j).trans
      (TxRead.Spans.keep both (tx.header.field (8 * j.val) 8 (by omega))).symm
  have moved : KeySpend p (Head (fun x => I x ∨ Inner pair 48 x) vm) s.mem (asked s.mem r wit) ctx
      witness key sig most := by
    refine h.args.kept same (fun _ at_ => .inl (.inl at_)) ?_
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
    exact ⟨found.2.1, found.2.2.1, found.2.2.2, rfl, rfl, rfl, args.2.1, nil.1, nil.2.1,
      args.2.2.2.1, args.2.2.1⟩
  have row : TxRead.entry s.mem (vm + 8 + 8) ctx.index = TxRead.entry m (r 13 + 8) ctx.index := by
    refine Eq.trans ?_ (entry_kept both tx h.args.index.2)
    rw [TxRead.entry, TxRead.entry]
    exact congrArg (fun a => readLE s.mem (a + word (8 * ctx.index)) 8) (header 1)
  rw [row]
  exact (TxRead.Spans.keep both ((tx.input _ h.args.index.2).field 64 8 (by decide))).trans h.table

/-- The engine of the constructor fits the premises of Execute. -/
theorem KeyEntry.opened
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ret : ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s) :
    KeyOpened p (Responds respond) H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main
      (r 10) (r 12) wit depth depth e fee most ctx witness key sig := by
  obtain ⟨w, -, cached⟩ := h.later vm pair main alt s ret
  have frame := h.frame ret
  have same := frame.same
  obtain ⟨keySpend, table⟩ := h.passed ret
  obtain ⟨-, -, -, -, ok⟩ := ret
  have args := ok.arguments
  have zeros := ok.zeros
  have headers := ok.headers
  have found := ok.found
  have fresh := ok.fresh
  have push := ok.pushFields
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  have wide : ∀ x, I x → I x ∨ Inner pair 48 x := fun _ => .inl
  have cells : Span (roots live vm pair) vm 440 := data.engine.protectedSpan.mono fun _ => .inl
  have link {t : Word × Array (BitVec 8)} (l : Linked p I m t) :
      Linked p (fun x => I x ∨ Inner pair 48 x) s.mem t :=
    ⟨l.1, l.2.1.mono wide, l.now frame⟩
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    args.1.trans (by rw [h.mask]; rfl)
  exact {
    world := w
    deep := h.deep
    aligned := ⟨data.engine.2.2.1, items.2.2.1⟩
    apart := items.apart cells
    tools := h.tools.after frame wide
    push := pushCode (vm := vm) (main := main) ⟨h.push.text, h.push.jump, h.push.make, h.push.type,
      h.push.barrier, h.push.alloc⟩ wide same
    program := link h.program
    spends := link h.spends
    build := h.build.carry wide same (by have := h.deep; omega)
    locking :=
      { h.lockAt with
        backing := h.script.mono wide
        contents := fun j hj => (same _ (h.script.2 j hj)).trans (h.lockAt.contents j hj) }
    size := h.size
    yes := h.yes
    fields := push
    header := headers.2.2.1
    plain := zeros.1
    callback := zeros.2.1
    unmarked := zeros.2.2.2.2.1
    fresh := by
      rw [← h.length.2]
      exact fresh
    counters := ⟨zeros.2.2.1, zeros.2.2.2.1⟩
    found := ⟨by
      rw [show readLE s.mem (vm + word 392) 8 = r 10 + 2 from found.2.1]
      exact h.args.full h.size, found.2.2.1⟩
    version := found.1
    active := by
      rw [word_]
      have on := h.rules.2.2
      generalize flags = f at on
      cases f
      decide +revert +kernel
    rows := ⟨h.rows.1, fun j hj => ⟨(h.rows.2 j hj).1, .inl (h.rows.2 j hj).2⟩⟩
    rowsAligned := h.rowsAligned
    shape := count h.shape
    args := keySpend
    table := table
    cached := cached
    steady := h.steady
    boxes := h.boxes }

/-- NewEngine returns an engine for the witness program. -/
theorem KeyEntry.start
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig) :
    ∃ vm pair main alt s,
      ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s := by
  obtain ⟨clean, push, active, minimal, segwit⟩ :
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
  have plain : Script.isPayToScriptHash (0x51 :: 0x20 :: key) = false := by
    simp [Script.isPayToScriptHash]
  have found : Script.witnessProgram? (0x51 :: 0x20 :: key) = some (1, key) := by
    simp [Script.witnessProgram?, h.size]
  obtain ⟨vm, pair, main, alt, before, t, path, last, step, ok⟩ := returns_program h.setup at_ clean
    push plain found h.top h.guard.1 h.guard.2 h.objects h.apart h.free h.parser h.unlockAt h.lockAt
    h.length.2 h.stack h.allocations minimal segwit active h.observed h.builder h.lookup h.length.1
    h.caches.1 h.caches.2 h.source h.even.1
  rw [h.size] at ok
  exact ⟨vm, pair, main, alt, t, before, path, last, step, ok⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a
Taproot key spend with a signature and at most one annex. The caller passes no
fetcher, so the hash type of the signature is not ANYONECANPAY. -/
theorem agree_taprootKey {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags
      ⟨coins.map Coin.output, i, tx⟩ witness key sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) :
    ∃ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap
        s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.start
  have opened := h.opened ret
  obtain ⟨-, room, -⟩ := h.later vm pair main alt s ret
  have regs : s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm := by
    obtain ⟨-, -, -, -, -, sp, g, ptr, -⟩ := ret
    exact ⟨sp.trans h.top, g, ptr⟩
  exact ⟨vm, pair, main, alt, s, ret, (agree_executeKey (t := invoke s ra) opened ordered selected
    spent left right held h.shape h.rules.2.1 h.rules.2.2 h.even.2 room rfl rfl regs.1 regs.2.1
    regs.2.2 rfl).mono fun t done => ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
