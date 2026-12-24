import BtcLean.Impl.ISA.RV64.OpCheckSigCaller
import BtcLean.Impl.ISA.RV64.OpCheckSigExecute
import BtcLean.Impl.ISA.Spend.KeyScriptCheck

/-!
  # btcd on RV64 agrees with Script for key scripts

  The locking script pushes one key and runs OP_CHECKSIG. This includes P2PK
  outputs. The unlocking script consists of nonempty data pushes.

  Checked claims:
  * NewEngine returns an engine, and every run of Execute returns.
  * Execute returns nil exactly if the Script rule accepts the spend.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {S V E : Service} {a : StackArea} {e fee : Nat} {m : Memory} {r : Nat → Word}
  {old ra : Word} {i count : Nat} {sigBytes pk : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {prior : List Script.Token} {sig key : Script.Token}

/-- Every run of the constructor's engine returns with the Script rule's
answer. -/
theorem KeyEntry.served
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sigBytes.length}
    (h : KeyEntry p live respond H S V E a e fee m r old ra (pk := pk) at_ flags ctx prior sig key)
    (index : i = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : sigBytes.length ≤ 10000) (depth : prior.length + 2 ≤ 1000) :
    ∃ vm pair main alt s, NewEngine.Returned p live respond old vm pair main alt r m at_.script
        (word sigBytes.length) at_.cap s ∧
      Served p (Responds respond) (KeyReturned live m old vm ra (r 27) prior.length flags sig.data
        (Spend.checkSigAnswer flags ctx .base pk sig.data key.data)) (invoke s ra) := by
  have positive : 0 < sigBytes.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (unlock.nil_iff.mp nil) (by simp)
  have nz : word sigBytes.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at len
    have zero : (0 : Word).toNat = 0 := rfl
    omega
  have bits : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
      (flags.witness = false → ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0) ∧
      (flags.witness = true → ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0) ∧
      (flags.p2sh = true → ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0) := by
    rw [h.mask]
    generalize flags = f
    cases f
    decide +revert +kernel
  obtain ⟨clean, push, minimal, off, on, p2sh⟩ := bits
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    have low := h.unlocking.access.layout.read.1
    have high := h.setup.read.1
    have guard := h.parser.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 128) % 2 ^ 64
    omega
  have plain := lock.noTemplates
  have pkSmall : pk.length ≤ 10000 := lock.length_le.trans (by decide)
  have source : Transaction p live old (r 13) := by
    have far := far_span h.spans.header
    exact ⟨h.spans.header.mono fun _ x => x.read, h.aligned.header, far.1, far.2⟩
  have built : ∃ vm pair main alt s, NewEngine.Returned p live respond old vm pair main alt r m
      at_.script (word sigBytes.length) at_.cap s := by
    cases wit : flags.witness with
    | false =>
      exact returns_unlessHash h.setup at_ (.inl nz) clean push (.inr plain.2) h.top
        h.unlocking.access.guard room h.objects h.apart h.free h.parser h.unlocking h.locking h.size
        small pkSmall h.stack h.allocations minimal (off wit) source h.even.1
    | true =>
      obtain ⟨hash, observed, helper⟩ := h.witness wit
      exact returns_witnessAbsent h.setup at_ (.inl nz) clean push plain.2 plain.1 h.top
        h.unlocking.access.guard room h.objects h.apart h.free h.parser h.unlocking h.locking h.size
        small pkSmall h.stack h.allocations minimal (on wit) (p2sh hash) observed helper source
        h.even.1
  obtain ⟨vm, pair, main, alt, s, ret⟩ := built
  obtain ⟨away, frame, array, calls⟩ := h.later vm pair main alt s ret
  have place : (r 14).toNat = ctx.index := by
    have := at_.valid.trans at_.fits
    rw [at_.index, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), index]
  exact ⟨vm, pair, main, alt, s, ret, execute_served ret h.setup h.engine h.parser h.unlocking
    h.locking h.execute h.dispatch
    (h.opcode.records.mono fun _ x => x.read) h.top h.free h.apart away frame array h.checks.1
    h.checks.2 h.even.2 unlock lock small depth h.size h.opcode h.depths.1 h.mask h.nocache h.spans
    h.aligned h.sized h.body place valid h.depths.2 h.covers h.calls calls⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on every
spend of a key script by nonempty data pushes. -/
theorem agree_keyScript {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sigBytes.length}
    (h : KeyEntry p live respond H S V E a e fee m r old ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ prior sig key)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sigBytes) (right : coin.output.scriptPubKey.code.val = pk)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : sigBytes.length ≤ 10000) (depth : prior.length ≤ 900) :
    ∃ vm pair main alt s, NewEngine.Returned p live respond old vm pair main alt r m at_.script
        (word sigBytes.length) at_.cap s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = scriptCheck flags coins i tx) (invoke s ra) := by
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).1
  obtain ⟨vm, pair, main, alt, s, ret, run⟩ :=
    h.served rfl valid unlock lock small (by omega)
  refine ⟨vm, pair, main, alt, s, ret, run.bind fun t done => .done ?_⟩
  have rule := Spend.scriptCheck_keyScript (flags := flags) ordered selected spent left right unlock
    lock small depth
  have rest : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | empty
    · simp [off]
    · simp [empty]
  rw [rest, Bool.and_true] at rule
  have same := done.verdict.trans rule.symm
  unfold KeyReturned at done
  split at done
  · exact ⟨done.1, done.2.1, same⟩
  · exact ⟨done.1, done.2.1, same⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
