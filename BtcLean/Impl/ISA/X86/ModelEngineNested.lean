import BtcLean.Impl.ISA.X86.EngineNestedVerdict
import BtcLean.Impl.ISA.X86.ModelEngineNative
import BtcLean.Impl.ISA.X86.ModelRedeemStack

/-!
  # btcd's NewEngine and Execute on concrete P2SH-wrapped witness programs on x86-64

  Both calls run in one memory with the linked program, any transaction and any witness that
  fit, and a runtime that answers all requests. So the premises of the theorem for witness
  programs inside P2SH hold together.

  Checked claims:
  * From the entry of NewEngine to the return of Execute, btcd agrees with the full Script
    check on every spend of a P2SH output whose redeem script is a version-zero witness program,
    with at most 4,000,000 witness items.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk redeem program : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {amount cache sc : Word} {given : Given}

/-- The readable addresses form whole blocks. -/
theorem user_blocks : Execute.Blocks permissions := fun x y same low => by
  change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 at low
  change 0x1000 ≤ y.toNat ∧ y.toNat < 2 ^ 47
  omega

/-- The example memory with a witness has the deeper stack for a P2SH spend. -/
theorem stocked_redeem (l : Fits body i input sig pk) (r : Room ledge items) :
    RedeemStack permissions Relied respond (stocked body i input sig pk items given)
      (asking flags i pk amount cache sc) f old tls :=
  { redeem_stack (flags := flags) (f := f) l with
    free := fun _ _ alive away => relied_apart alive away (by decide) (by decide) (by decide)
    objects := fun vm pair t via => by
      obtain ⟨rfl, rfl, -⟩ := pair_place (stocked_used l r) via fun _ => relied_busy
      exact ⟨object_deep (by decide), object_deep (by decide)⟩
    room := by
      change (readLE (stocked body i input sig pk items given) (thread + 16) 8).toNat < _
      rw [stocked_guard r]
      decide }

/-- The functions that build and compare a push are in the example memory. -/
theorem stocked_push (l : Fits body i input sig pk) (r : Room ledge items) :
    NewEngine.PushCode permissions Relied (stocked body i input sig pk items given) old := by
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old (stocked body i input sig pk items given) base text
        (UserSpan permissions.executable base text.size) :=
    stocked_symbol r (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded Relied old (stocked body i input sig pk items given) base bytes
        (UserSpan permissions.readable base bytes.size) :=
    stocked_symbol r (symbol_root (List.mem_append_right code mem)) (described l mem)
  exact ⟨image (by simp [code, engine]),
    const (by simp [data, OpCheckSig.tables, GoType.base, GoType.image]),
    image (by simp [code, hashing]),
    const (by simp [data, OpCheckSig.tables, GoElement.base, GoElement.image]),
    image (by simp [code, OpCheckSig.texts]), image (by simp [code, OpCheckSig.texts]),
    image (by simp [code, OpCheckSig.texts])⟩

/-- This heap is large enough for three scripts. -/
theorem nested_reserve {room : Nat} (total : 10546 * levy + 10 ^ 10 ≤ room) :
    Loop.nestedBudget heap levy spares ≤ room := by
  have := charged 24
  have := charged 96
  unfold Loop.nestedBudget WitnessStart.startCost spares
  generalize levy = most at *
  omega

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
spend of a version-zero witness program inside P2SH that fits in the example. The input script is
the push of the redeem script. The witness script and the items can be anything. -/
theorem engine_nested_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = pushEncoding redeem)
    (right : coin.output.scriptPubKey.code.val = pk) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program)) (active : flags.witness = true)
    (both : flags.p2sh = true) (many : (tx.inputWitness i).length ≤ 4000000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    WitnessChecks true tx.body i input (pushEncoding redeem) pk (tx.inputWitness i)
      (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec flags f
      (scriptCheck flags coins i tx) := by
  obtain ⟨tail, eq, length⟩ := Loop.scriptHash_head lock
  have short : pk.length ≤ 10000 := by
    rw [eq, List.length_cons, List.length_cons, length]
    decide
  have small : redeem.length ≤ 42 := (Spend.witnessProgram_shape found).1
  have size : (pushEncoding redeem).length ≤ 10000 :=
    (pushEncoding_length_le (by omega)).trans (by omega)
  have l := fits_of bounds selected left size short
  have r := ledge_room many few
  have h := witness_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (cache := WitnessFixture.cache ledge) (sc := 0)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
    (depth := 2704 + reach) (n := 10000 * levy + purse) (given := .none) l r rfl
    (Spend.parses_of_isPushOnly (Loop.push_only (by omega))) (Spend.parses_of_scriptHash lock)
    (fun _ => both) rfl (by decide) (by decide)
  obtain ⟨g, more⟩ := witness_supplies (given := .none) l r
  obtain ⟨vm, pair, main, alt, s, cap, ret, run⟩ := h.nested_spends g more
    (stocked_arguments l r few rfl rfl (UInt64.ofBitVec_toBitVec _)) (stocked_hashes r few 0)
    (stocked_push l r) (stocked_redeem l r) (witness_fetch r)
    (push_runtime (stocked_used l r) (by omega) fun _ => relied_busy)
    copy_cheap (fun _ => long_witness (stocked_few r)) (nested_reserve (by decide)) ordered selected
    spent left right rfl lock found active (.inr user_blocks)
    (C := fun _ _ x => x = 0) (held := fun _ _ _ => rfl)
    (checks := fun K heap _ => (g.runtime.signing K heap).checks)
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ :=
    built_place (stocked_used l r) ret fun _ => relied_busy
  exact ⟨s, _, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
