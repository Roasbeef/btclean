import BtcLean.Impl.ISA.X86.ExecuteKeyEntry
import BtcLean.Impl.ISA.Spend.KeyScriptCheck

/-!
  # btcd on x86-64 agrees with Script for key scripts, given the opcode

  The locking script pushes one key and runs OP_CHECKSIG. This includes P2PK
  outputs. The unlocking script consists of nonempty data pushes. The entry
  assumes that opcodeCheckSig returns the answer of the Script rule.

  Checked claims:
  * NewEngine returns an engine, and every run of Execute returns.
  * Execute returns nil exactly if the Script rule accepts the spend.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {f : Flags} {old fs ra : Word} {i count : Nat} {sigBytes pk : List UInt8}
  {flags : Script.Flags} {answer : Except Script.ScriptError Bool} {prior : List Script.Token}
  {sig key : Script.Token}

/-- Every run of the constructor's engine returns with the answer of the
opcode. -/
theorem KeyEntry.served
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length}
    (h : KeyEntry p live respond m r f old fs ra (pk := pk) at_ flags answer prior sig key)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : sigBytes.length ≤ 10000) (depth : prior.length + 2 ≤ 1000) :
    ∃ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m at_.script
        (word sigBytes.length) at_.cap s ∧
      Served p (Responds respond) (KeyReturned live m old fs vm (r 5) ra (r 14) prior.length flags
        sig.data answer) (invoke s ra) := by
  have positive : 0 < sigBytes.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (unlock.nil_iff.mp nil) (by simp)
  have nz : word sigBytes.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at len
    have zero : (0 : Word).toNat = 0 := rfl
    omega
  have bits : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh := by
    rw [h.mask]
    generalize flags = f
    cases f
    decide +revert +kernel
  obtain ⟨clean, push, minimal, active, hash⟩ := bits
  have room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat := by
    have low := h.unlocking.access.layout.read.1
    have high := h.setup.read.1
    have guard := h.parser.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 232) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 136) % 2 ^ 64
    omega
  have plain := lock.noTemplates
  have pkSmall : pk.length ≤ 10000 := lock.length_le.trans (by decide)
  have built : ∃ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m
      at_.script (word sigBytes.length) at_.cap s := by
    cases wit : flags.witness with
    | false =>
      exact returns_unlessHash h.setup at_ (.inl nz) clean push (.inr plain.2) h.top h.zero.1
        h.zero.2 h.unlocking.access.guard room h.objects h.apart h.free h.parser h.unlocking
        h.locking h.size small pkSmall h.stack h.allocations minimal (active.trans wit) h.source
        h.link.1
    | true =>
      obtain ⟨p2sh, observed, build, test⟩ := h.witness wit
      exact returns_witnessAbsent h.setup at_ observed (.inl nz) clean push minimal
        (active.trans wit) (hash.trans p2sh) plain.2 plain.1 h.top h.zero.1 h.zero.2 h.link.1
        h.objects h.apart h.free h.parser h.unlocking h.locking h.size small pkSmall h.stack
        h.allocations build test h.source
  obtain ⟨vm, pair, main, alt, s, ret⟩ := built
  obtain ⟨outside, deep, gap, runs⟩ := h.later vm pair main alt s ret
  exact ⟨vm, pair, main, alt, s, ret, execute_served ret h.setup h.engine h.parser h.unlocking
    h.locking h.dispatch h.top (fun a n alive sep => (h.free a n alive sep).clear)
    (fun a b t via => (h.apart a b t via).imp ClearAt.clear ClearAt.clear)
      outside deep gap h.checks.1 h.checks.2 h.link.2 clean
    (.inl unlock) lock small depth h.size runs⟩

/-- btcd's NewEngine and Execute on x86-64 agree with the Script rule on every
spend of a key script by nonempty data pushes, if opcodeCheckSig returns the
answer of the rule. -/
theorem agree_keyScript_of_runs {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length}
    (h : KeyEntry p live respond m r f old fs ra (pk := pk) at_ flags
      (Spend.checkSigAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base pk sig.data key.data)
      prior sig key)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sigBytes) (right : coin.output.scriptPubKey.code.val = pk)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (unlock : Spend.PushSequence sigBytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (small : sigBytes.length ≤ 10000) (depth : prior.length ≤ 900) :
    ∃ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m at_.script
        (word sigBytes.length) at_.cap s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 4 = old + 208 ∧
        (t.regs 0 == 0) = scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.served unlock lock small (by omega)
  refine ⟨vm, pair, main, alt, s, ret, run.bind fun t done => .done ?_⟩
  have rule := Spend.scriptCheck_keyScript (flags := flags) ordered selected spent left right unlock
    lock small depth
  have rest : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | empty
    · simp [off]
    · simp [empty]
  rw [rest, Bool.and_true] at rule
  obtain ⟨pc, sp, same⟩ := done.verdict
  exact ⟨pc, sp, same.trans rule.symm⟩

end BtcLean.Impl.ISA.X86.Execute
