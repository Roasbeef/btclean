import BtcLean.Impl.ISA.X86.EngineMalformedPath
import BtcLean.Impl.ISA.Spend.CandidateFlags

/-!
  # A malformed scriptSig outside the active P2SH template on x86-64

  With a 23-byte scriptPubKey, the constructor can read the template
  before either parser runs. The installed bytes decide that branch
  even when the locking script itself fails to parse.

  Checked claims:
  * With P2SH disabled or a nonmatching scriptPubKey, a malformed
    scriptSig returns the parser error for every bounded locking length.
  * The resulting caller reads back error 27 under the block weight bound.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open Spend Spend.Malformed NewEngine WithWitness
open Tokenizer (word)
open RV64 (Span)
open RV64.EngineWitness (old live high separate)

set_option maxRecDepth 65536

private theorem entryRead (a : Word) (_h : a.toNat % 8 = 0)
    (size : a.toNat + 8 ≤ 0x2000000) : UserSpan permissions.readable a 8 :=
  readable (size.trans (by decide))

variable {block : BtcLean.Block} {tx : Tx} {coins : List Coin} {i n : Nat} {input : TxIn}
  {coin : Coin} {m : Memory}

/-- When the P2SH check is disabled or the locking bytes fail its
template test, the constructor returns the failed scriptSig parse
and the corresponding verdict. -/
theorem rejectOutside (flags : Script.Flags)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (bad : ¬Parses input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : flags.p2sh = true →
      Script.isPayToScriptHash coin.output.scriptPubKey.code.val = false)
    (caller : WitnessCaller m i tx.body.inputs.val.length n input.scriptSig.code.val
      coin.output.scriptPubKey.code.val images) :
    RejectedParse permissions live protect reply old 0
      (registers flags i coin.output.scriptPubKey.code.val) .unknown m 0xc000
      input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  by_cases candidate : word coin.output.scriptPubKey.code.val.length = 23
  case neg =>
    exact reject flags order selected spent fit bad sigOk pkOk candidate caller
  have len : coin.output.scriptPubKey.code.val.length = 23 := by
    have h := congrArg BitVec.toNat candidate
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  obtain ⟨env, _, parser, _⟩ := prepared (original valid fit sigOk pkOk caller).1
  let r := registers flags i coin.output.scriptPubKey.code.val
  let e := SplitFixture.entryIn valid fit caller.1 entryRead
  have first := invalid (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) bad sigOk
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := caller.1.readField (i := 6) rfl
  have link : readLE m (r 4) 8 = 0x5000 := caller.1.readField (i := 7) rfl
  have outside : OutsideHash permissions live m old r := by
    intro enabled _
    have on : flags.p2sh = true := (btcdFlagArgument_p2sh flags).2.symm.trans enabled
    change UserSpan permissions.readable 0x9000 23 ∧ Span live 0x9000 23 ∧
      DisjointRead old 296 0x9000 23 ∧ _
    exact ⟨readable (by decide), high (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      (RV64.Verify.P2SH.matches_of_bytes (SplitFixture.lockingIn caller.1) len).trans
        (plain on)⟩
  have ne : r 3 ≠ 0 := by
    change word coin.output.scriptPubKey.code.val.length ≠ 0
    rw [candidate]
    decide
  have runtime : Objects permissions live reply old 0 r .unknown m := allocations
  obtain ⟨vm, t, path, reached⟩ := requestScriptsUnlessHash env e (.inr ne)
    (btcdFlagArgument_clean flags).2 (btcdFlagArgument_pushOnly flags).2 outside
    rfl rfl rfl first.access.guard (by rw [guard]; decide) runtime.1
  obtain ⟨pair, u, run, start⟩ := reached.toLoop env (runtime.2 vm t path)
  have both : ViaPair permissions live reply old 0 vm pair r .unknown m u := ⟨t, path, run⟩
  obtain ⟨_, s, trace, req⟩ := start.first env sigOk
  rw [scriptCheck_parseFailure flags order selected spent (.inl bad)]
  exact first.run parser (errorImage caller) env responses start.kept sigOk start.saved rfl
    (by rw [link]; decide) (both.append trace) req

/-- A selected input in a block within the weight limit returns the
boxed parser error for a malformed scriptSig outside active P2SH. -/
theorem rejectOutside_of_weight (raw : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬Parses input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : flags.p2sh = true →
      Script.isPayToScriptHash coin.output.scriptPubKey.code.val = false) :
    let n := (tx.inputWitness i).length
    let u := input.scriptSig.code.val
    let v := coin.output.scriptPubKey.code.val
    let start := memory raw i tx.body.inputs.val.length n u v
    Script.scriptCheck flags coins i tx = false ∧
      WitnessCaller start i tx.body.inputs.val.length n u v images ∧
      ∃ t, Path start flags i u v t ∧ (t.regs 3 == 0) = Script.scriptCheck flags coins i tx := by
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  have fit : tx.body.inputs.val.length ≤ 2 ^ 21 :=
    le_trans (TxLimits.of_weight weight member).inputs (by decide)
  have caller := installed raw valid fit sigOk pkOk (tx.inputWitness i).length
  have verdict := scriptCheck_parseFailure flags order selected spent (.inl bad)
  obtain ⟨vm, pair, j, hj, why, active, s, u, entry, failed, path, reason, reached,
    saved, args, via, before, t, trace, ret, step, pc, top, base, thread, fs, lo, hi,
    engine, table, ne, packed, _⟩ :=
    rejectOutside flags order selected spent fit bad sigOk pkOk plain caller
  have link := caller.1.readField (i := 7) (base := 0x8000) (value := 0x5000) rfl
  refine ⟨verdict, caller, t, ?_, by rw [verdict]; exact beq_eq_false_iff_ne.mpr ne⟩
  exact ⟨vm, pair, j, hj, why, active, s, u, entry, failed, path, reason, reached,
    saved, args, via, ⟨before, t, trace, ret, step, rfl⟩, pc.trans link,
    top, base, thread, fs, lo, hi,
    engine, table, ne, packed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
