import BtcLean.Impl.ISA.RV64.ScriptHashBuilt
import BtcLean.Impl.ISA.RV64.ScriptHashEntry
import BtcLean.Impl.ISA.RV64.ScriptHashExecute
import BtcLean.Impl.ISA.Spend.ScriptHashKeyCheck

/-!
  # P2SH on btcd for RV64

  Checked claims:
  * On an engine that is marked as P2SH, Execute agrees with the Script rule
    for every spend of a one-key redeem script by nonempty data pushes. This
    includes a redeem script with the wrong hash and every wrong signature.
  * NewEngine returns such an engine for a P2SH output, and Execute on this
    engine agrees with the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra sdata scap data cap txs : Word}
  {unlocking digest : List UInt8} {prior : List Script.Token} {sig redeem key : Script.Token}
  {flags : Script.Flags} {t : State} {depth e k fee e' fee' budget i : Nat} {coins : List Coin}
  {tx : Tx} {input : TxIn} {coin : Coin}

/-- Execute agrees with the Script rule. -/
theorem agree_scriptHashKey (services : Services p lib H S V E e fee e' fee' k)
    (h : Opened p H I S V E m old g vm pair main sdata scap data cap txs depth e e' k unlocking
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = unlocking)
    (right : coin.output.scriptPubKey.code.val = Spend.payToScriptHashScript digest)
    (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, redeem])) (few : prior.length ≤ 899)
    (lock : Spend.KeyScript redeem.data key) (pushed : 1 ≤ key.opcode.toNat)
    (even : ra &&& ~~~1 = ra)
    (cost : ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices i) redeem.data sig.data heap + H.charge 1 ≤ budget)
    (room : spendCost H (prior.length + 2) fee budget ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have rule := Spend.scriptCheck_scriptHashKey (flags := flags) ordered selected spent left right
    active h.hash seq lock h.short few
  have rest : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | empty
    · simp [off]
    · simp [empty]
  rw [rest, Bool.and_true] at rule
  refine executeRun services h seq (by omega) lock pushed even cost room pc link top thread ptr mem
    fun u pc sp g' answer kept => .done ⟨pc, sp, g', ?_, kept⟩
  rw [rule, Bool.eq_iff_iff, answer, Bool.and_eq_true, decide_eq_true_iff]
  refine and_congr_right fun _ => ?_
  rcases Spend.checkSigAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base redeem.data sig.data
    key.data with _ | _ | _ <;> simp [Spend.passes]

variable {live : Word → Prop} {respond : State → Option State} {r : Nat → Word} {count : Nat}

/-- NewEngine leaves the inputs of Execute alone. -/
theorem HashEntry.frame {ctx : Script.SpendContext} {need : Nat} {alt : Word} {s : State}
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length}
    (h : HashEntry p live I respond H S V E depth e fee e' fee' k budget m r old ra at_ digest flags
      ctx need sig redeem)
    (ret : ReturnedHash p live respond old vm pair main alt r m at_.script (word unlocking.length)
      at_.cap s) : GoFrame p H ⟨base old, depth, 392⟩ (r 27) I m s.mem := by
  obtain ⟨w, -, -⟩ := h.later vm pair main alt s ret
  obtain ⟨-, -, -, -, ok, -⟩ := ret
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have same (x : Word) (input : I x) : s.mem x = m x := by
    obtain ⟨alive, away⟩ := h.inputs x input
    refine byte_of_read (data.kept x 1 ⟨by have := x.isLt; omega, fun j hj => ?_⟩ (at_byte away))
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
      off := fun x input => w.frame.off x (.inl input)
      same := same
      safe := fun x input => w.frame.safe x (.inl input) }

/-- The engine of the constructor fits the premises of Execute. -/
theorem HashEntry.opened {ctx : Script.SpendContext} {need : Nat} {alt : Word} {s : State}
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length}
    (h : HashEntry p live I respond H S V E depth e fee e' fee' k budget m r old ra at_ digest flags
      ctx need sig redeem) (some_ : 0 < unlocking.length)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (ret : ReturnedHash p live respond old vm pair main alt r m at_.script (word unlocking.length)
      at_.cap s) :
    Opened p H (fun x => I x ∨ Inner pair 48 x) S V E s.mem old (r 27) vm pair main at_.script
      at_.cap (r 10) (r 12) (r 13) depth e e' k unlocking digest flags ctx := by
  obtain ⟨w, -, -⟩ := h.later vm pair main alt s ret
  obtain ⟨-, -, -, -, ok, marked⟩ := id ret
  have args := ok.arguments
  have zeros := ok.zeros
  have fresh := ok.fresh
  have headers := ok.headers
  have place := ok.input
  have short := h.short
  have nz : word unlocking.length ≠ 0 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change unlocking.length = 0 at this
    omega
  have push := ok.pushFields nz
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  have wide : ∀ x, I x → I x ∨ Inner pair 48 x := fun _ => .inl
  have frame := h.frame ret
  have same := frame.same
  have script {b c : Word} {bytes : List UInt8} (source : ParseInput p live m old (r 27) b c bytes)
      (span : Span I b bytes.length) :
      ParseInput p (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) b c bytes :=
    { source with
      backing := span.mono wide
      contents := fun j hj => (same _ (span.2 j hj)).trans (source.contents j hj) }
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    args.1.trans (by rw [h.mask]; rfl)
  rw [ite_eq_right nz] at fresh
  rw [ite_eq_right nz, ite_eq_right nz] at fresh
  have listed := headers.1
  simp only [NewEngine.SliceAt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] at listed
  have header := headers.2.2.1
  have cells : Span (roots live vm pair) vm 440 :=
    data.engine.protectedSpan.mono fun _ => .inl
  exact {
    world := w
    deep := h.deep.1
    room := h.deep.2
    aligned := ⟨data.engine.2.2.1, items.2.2.1⟩
    apart := items.apart cells
    tools := h.tools.after frame wide
    handlers := h.handlers.after frame wide
    images := h.images.later frame wide
    depths := h.depths
    opcodes := (h.opcodes.after same).mono wide
    table := h.table
    unlocking := script h.unlockAt h.scripts.1
    locking := script h.lockAt h.scripts.2
    hash := h.hash
    short := h.short
    fields := push
    header := header
    version := zeros.1
    callback := zeros.2.1
    marked := marked
    clean := by
      rw [word_]
      generalize flags = f
      cases f
      decide +revert +kernel
    fresh := fresh
    counters := ⟨zeros.2.2.1, zeros.2.2.2.1⟩
    listed := ⟨listed.1, listed.2.2⟩
    list := ⟨⟨data.array.1.2.1.1, fun j hj => .inr (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)⟩, data.array.1.2.1, data.array.2.2.1⟩
    entry := by
      have second := data.locking
      rw [h.size] at second
      exact second
    inputs := {
      flags := word_
      copied := fun j => (args.2.2 j).trans (Spend.TxRead.Spans.keep
        (fun x (far : OpCheckSig.Far p I old x) => same x far.live)
        (h.spans.header.field (8 * j.val) 8 (by omega))).symm
      index := place.1.trans (at_.index.trans (by rw [index]))
      cache := by
        rw [show readLE s.mem (vm + word 88) 8 = r 16 from args.2.1]
        exact h.cache.now (fun x far => ⟨far.read, wide x far.live, far.away⟩)
          fun x far => same x far.live
      route := ⟨zeros.2.2.2.2.1, zeros.2.2.2.2.2.1⟩
      spans := (h.spans.kept fun x far => same x far.live).widen wide
      aligned := aligned_kept h.aligned (fun x (far : OpCheckSig.Far p I old x) => same x far.live)
        h.spans
      sized := h.sized.kept (fun x (far : OpCheckSig.Far p I old x) => same x far.live) h.spans
      body := (h.spans.body fun x far => same x far.live).trans h.body
      valid := valid } }

/-- NewEngine returns an engine that fits the premises of Execute. -/
theorem HashEntry.start {ctx : Script.SpendContext} {need : Nat}
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length}
    (h : HashEntry p live I respond H S V E depth e fee e' fee' k budget m r old ra at_ digest flags
      ctx need sig redeem) (some_ : 0 < unlocking.length)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (pushes : Script.isPushOnly unlocking = true) :
    ∃ vm pair main alt s, ReturnedHash p live respond old vm pair main alt r m at_.script
        (word unlocking.length) at_.cap s ∧
      Opened p H (fun x => I x ∨ Inner pair 48 x) S V E s.mem old (r 27) vm pair main at_.script
        at_.cap (r 10) (r 12) (r 13) depth e e' k unlocking digest flags ctx ∧
      (s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm) ∧ need ≤ H.room s.mem ∧
      ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
        OpCheckSig.checkCost H S V E (checkArea old depth)
          (redeemCall (r 27) vm arr data cap slices ctx.index) redeem.data sig.data heap +
            H.charge 1 ≤ budget := by
  obtain ⟨clean, push, active, minimal, witness⟩ :
      ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0 := by
    have rules := h.rules
    rw [h.mask]
    generalize flags = f at rules
    cases f
    decide +revert +kernel
  obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_hash h.setup at_ clean push active h.top h.objects
    h.engine h.array h.free h.parser h.scanner h.unlockAt h.lockAt h.size
    (Script.isPayToScriptHash_scriptHashScript h.hash) h.short pushes h.stack
    h.allocations minimal witness h.source h.even.1
  obtain ⟨-, room, cost⟩ := h.later vm pair main alt s ret
  refine ⟨vm, pair, main, alt, s, ret, h.opened some_ index valid ret, ?_, room, cost⟩
  obtain ⟨-, -, -, -, ok, -⟩ := ret
  obtain ⟨-, sp, g, ptr, -⟩ := ok
  exact ⟨sp.trans h.top, g, ptr⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on every
P2SH spend of a one-key redeem script by nonempty data pushes. -/
theorem agree_scriptHash
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length}
    (h : HashEntry p live I respond H S V E depth e fee e' fee' k budget m r old ra at_ digest flags
      ⟨coins.map Coin.output, i, tx⟩ (spendCost H (prior.length + 2) fee budget) sig redeem)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = unlocking)
    (right : coin.output.scriptPubKey.code.val = Spend.payToScriptHashScript digest)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, redeem])) (few : prior.length ≤ 899)
    (lock : Spend.KeyScript redeem.data key) (pushed : 1 ≤ key.opcode.toNat) :
    ∃ vm pair main alt s, ReturnedHash p live respond old vm pair main alt r m at_.script
        (word unlocking.length) at_.cap s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  have some_ : 0 < unlocking.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (seq.nil_iff.mp nil) (by simp)
  obtain ⟨vm, pair, main, alt, s, ret, opened, ⟨sp, g, ptr⟩, room, cost⟩ := h.start some_ rfl
    (List.getElem?_eq_some_iff.mp selected).1 seq.dataPushes.pushOnly
  exact ⟨vm, pair, main, alt, s, ret, (agree_scriptHashKey (t := invoke s ra) h.services opened
    ordered selected spent left right h.rules.1 (.inl h.rules.2) seq few lock pushed h.even.2 cost
    room rfl rfl sp g ptr rfl).bind fun t done => .done ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
