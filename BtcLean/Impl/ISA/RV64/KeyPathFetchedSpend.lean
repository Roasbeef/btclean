import BtcLean.Impl.ISA.RV64.KeyPathBuilt
import BtcLean.Impl.ISA.RV64.KeyPathFetched

/-!
  # A Taproot key spend on btcd for RV64 with every hash type

  Checked claims:
  * NewEngine asks the fetcher for the spent output and returns an engine that
    fits the premises of Execute.
  * NewEngine and Execute together answer as the Script rule, for a witness of
    a signature and at most one annex. The hash type may be ANYONECANPAY.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

set_option maxRecDepth 32768

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth below e fee most i count : Nat}
  {old ra wit vm pair main alt n rows' row method out q : Word} {witness : List (List UInt8)}
  {sig key : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0}

/-- The table is a fresh object for the caller of NewEngine too. -/
private theorem fresh
    (ret : ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap n row method out
      q s) : Allocated p live (lookup old) q (8 * n.toNat) := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, store, -⟩, -⟩ := ret
  exact ⟨⟨store.1.1, store.1.2.1, store.1.2.2.mono fun _ no mem =>
    no (.inl (.inl (.inl (.inl (.inl mem)))))⟩, store.2⟩

private theorem word_bytes {heap : Memory} {a : Word} (same : readLE heap a 8 = readLE m a 8) :
    ∀ i < 8, heap (a + word i) = m (a + word i) := by
  intro i lt
  have byte (m : Memory) : ((readLE m a 8) >>> (8 * i)).truncate 8 = m (a + word i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases i <;> interval_cases j <;> simp [readLE, word]
  rw [← byte heap, ← byte m, same]

/-- The engine of the constructor fits the premises of Execute. -/
theorem KeyFetched.opened
    (h : KeyFetched p live I respond H depth below e fee most m r old ra wit n rows' row method out
      at_ flags ctx witness key sig)
    (ret : ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap n row method out
      q s) :
    KeyOpened p (Responds respond) H
      (fun x => I x ∨ Inner pair 48 x ∨ Inner (cell r q) 8 x) s.mem old (r 27) vm pair main
      (r 10) (r 12) wit depth depth e fee most ctx witness key sig := by
  obtain ⟨w, -, cached⟩ := h.later vm pair main alt q s ret
  have table := fresh ret
  obtain ⟨args, spent⟩ := h.args q table
  obtain ⟨-, -, -, -, -, -, -, -, ok, held⟩ := ret
  have wide : ∀ x, I x → I x ∨ Inner pair 48 x ∨ Inner (cell r q) 8 x := fun _ => .inl
  have frame := h.frame ok w wide
  have same (x : Word) (mem : I x ∨ Inner (cell r q) 8 x) :
      s.mem x = storeLE 8 m (cell r q) out x := by
    rcases mem with input | own
    · refine (frame.same x input).trans (ScriptHash.byte_of_read ?_).symm
      refine (entry_apart table h.look.inside
        ⟨by have := x.isLt; omega, fun j hj => ?_⟩).read_store _ _
      obtain rfl : j = 0 := by omega
      simpa using (h.inputs x input).1
    have at_ : cell r q + word (x - cell r q).toNat = x := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← at_]
    exact word_bytes (held.trans (readLE_store64 ..).symm) _ own
  obtain ⟨keySpend, spent⟩ := h.arguments ok w args spent same
    (fun _ mem => mem.elim .inl fun own => .inr (.inr own)) fun _ => .inl
  exact h.toKeyBase.opened ok w wide cached (args.full h.size) keySpend spent

/-- NewEngine returns an engine with the spent output. -/
theorem KeyFetched.start
    (h : KeyFetched p live I respond H depth below e fee most m r old ra wit n rows' row method out
      at_ flags ctx witness key sig) :
    ∃ vm pair main alt q s, ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap
      n row method out q s := by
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
  obtain ⟨vm, pair, main, alt, s, path, ready, first⟩ := reaches_program h.setup at_ clean
    push plain found h.top h.guard.1 h.guard.2 h.objects h.apart h.free h.parser h.unlockAt h.lockAt
    h.length.2 h.stack h.allocations minimal segwit active h.observed h.builder h.length.1 h.source
  obtain ⟨_, _, objects, -, -⟩ := id path
  obtain ⟨clear, pairClear⟩ := h.apart vm pair _ objects
  obtain ⟨read, write, low⟩ := lookup_spans h.lockAt h.setup
  obtain ⟨q, u, table, before, t, call, ret, last, ok, held⟩ := ready.finishLookup first h.look
    (programModel_some h.lockAt (by simp [h.size]) _ _ _ _ _ _ _) h.cache h.setup h.stack h.source
    h.free clear pairClear h.lookup read write h.guard.1 h.parser.guard h.parser.apart
    (by have := h.parser.room; omega) h.top h.even.1 (h.tables _ _ _ _ _ path)
    fun q u via => h.outputs _ _ _ _ _ q u path via
  rw [h.size] at ok
  exact ⟨vm, pair, main, alt, q, t, s, u, before, path, table, call, ret, last, ok, held⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a
Taproot key spend with a signature and at most one annex, for every hash type.
The caller passes a fetcher that knows the spent output. -/
theorem agree_taprootFetched {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : KeyFetched p live I respond H depth below e fee most m r old ra wit n rows' row method out
      at_ flags ⟨coins.map Coin.output, i, tx⟩ witness key sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) :
    ∃ vm pair main alt q s, ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap
        n row method out q s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.start
  have opened := h.opened ret
  obtain ⟨-, room, -⟩ := h.later vm pair main alt q s ret
  have regs : s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm := by
    obtain ⟨-, -, -, -, -, -, -, -, ⟨-, sp, g, ptr, -⟩, -⟩ := ret
    exact ⟨sp.trans h.top, g, ptr⟩
  exact ⟨vm, pair, main, alt, q, s, ret, (agree_executeKey (t := invoke s ra) opened ordered
    selected spent left right held h.shape h.rules.2.1 h.rules.2.2 h.even.2 room rfl rfl regs.1 regs.2.1
    regs.2.2 rfl).mono fun t done => ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
