import BtcLean.Impl.ISA.FinalTokenPlace
import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.RV64.LoopNativeInput
import BtcLean.Impl.ISA.RV64.LoopNestedInput
import BtcLean.Impl.ISA.RV64.ModelProgram

/-!
# The example for P2WPKH and P2WSH spends on RV64

The theorems about `Execute` for a version-zero witness program assume facts about the
machine. The example memory meets them all, for the program as an output script and inside
P2SH.

Checked claims:

* `native_example` and `nested_example`: on the example `Execute` agrees with the full
  Script check for every such input, with any witness of at most 1,000 items and without any
  assumption about the machine. `ModelVerdict` has longer witnesses, for `NewEngine` and
  `Execute` together.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Spend (parses_nil)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash pushEncoding scriptCheck witnessProgram?)
open BtcLean.Serialize

variable {b : Board} {ctx : SpendContext} {c : Scene} {flags : Script.Flags} {link : Word}
  {program redeem : List UInt8}

/-- The engine holds the program and the witness of the input. The program is a part of the
script `k`. -/
theorem program_input (l : b.scene.Fits) {k d : Nat} (lt : k < 2)
    (place : b.prog = (b.pair k).2.1 + word d ∧ b.prog ≠ 0)
    (part : (b.pair k).1.drop d = program) (some' : 0 < program.length)
    (size : b.size = program.length)
    (zero : b.version = 0) :
    WitnessHeld permissions (spot 0) b.scene.index b.prog program Scene.table
        (b.scene.things b.scene.items.length) b.scene.items.length granted b.memory ∧
      Programs (spot 0) b.prog program.length b.memory := by
  obtain ⟨tx, lined, index, slice⟩ := input_slice l
  obtain ⟨span, text⟩ := (listed l k lt).code
  have length := congrArg List.length part
  rw [List.length_drop] at length
  have many : (b.scene.things b.scene.items.length).length ≤ 4000000 := by
    rw [things_length]
    exact l.items
  refine ⟨⟨tx, lined, index, by rwa [things_length], ?_, Nat.lt_of_le_of_lt many (by decide),
    ⟨?_, fun i h => ?_⟩, place.2, ?_⟩,
    memory_word (k := 49) (by decide), size ▸ memory_word (k := 50) (by decide),
    (memory_word (k := 48) (by decide)).trans (congrArg word zero)⟩
  · exact (witnessed l).kept fun _ h => given_granted h
  · rw [place.1, ← length]
    exact span.field d _ (by omega)
  · rw [place.1, word, word, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (text (d + i) (by omega)).trans ?_
    simp [← part]
  · have : (b.pair k).1.length ≤ 10000 := by
      unfold Board.pair
      split
      · exact l.sig
      · exact l.pk
    omega

/-- The heap budget for a witness program. -/
private theorem program_price : programBudget (b.job ctx fee 0x2000) fee 24000 ≤ 10002 * fee := by
  have one : (b.job ctx fee 0x2000).fee = fee := rfl
  have two : (b.job ctx fee 0x2000).H = arena.strict := rfl
  rw [programBudget, one, two]
  simp only [verifyPrice, WitnessKeyHash.payCost, charge_eq]
  have : fee = 2 ^ 32 := rfl
  omega

/-- On the example `Execute` agrees with the full Script check for every output with a
version-zero witness program. -/
theorem native_example {coins : List Coin} {tx : Tx} {coin : Coin} (l : c.Fits)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (none : c.sig = []) (witness : tx.inputWitness c.index = c.items)
    (few : c.items.length ≤ 1000)
    (found : witnessProgram? c.pk = some (0, program)) (active : flags.witness = true) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    let b := c.native flags 0 program.length ctx.amount.toBitVec
    Served permissions (library arena) (Returned (b.job ctx fee 0x2000) (dawn 0x3000 rest) link
      (scriptCheck flags coins c.index tx = true) (b.state link)) (b.state link) := by
  intro ctx b
  obtain ⟨shape, low, high⟩ := program_shape found
  have parses : Spend.Parses c.pk := by
    rw [shape]
    exact (Spend.parses_cons _ _).mpr ⟨⟨0, []⟩, _, rfl, (Spend.parses_cons _ _).mpr
      ⟨_, _, Script.read_directPush (by omega), parses_nil⟩⟩
  have some' : 0 < program.length := by omega
  refine (loop_needs (b := b) (ctx := ctx) l body rfl
    ⟨by change Spend.Parses c.sig; rw [none]; exact parses_nil, parses⟩).native_accepts
      (witness_needs l body rfl) (prog := 0x9002) (wit := Scene.table)
      (items := c.things c.items.length) (room := c.items.length) (program := program)
      (more := 0)
      ⟨dawned l parses (.inr (program_bare found)) (by decide) (by decide) ?_, ⟨rfl, rfl, none⟩,
        ⟨rfl, rfl⟩, ?_, (by decide : 48 ≤ 136), ?_⟩
      (fun many => absurd many (Nat.not_lt.mpr (by
        rw [things_length]
        exact few.trans (by decide))))
      ordered (body ▸ l.selected) spent rfl pk (by rw [things_bytes]; exact witness) found active
  · have := Nat.mul_le_mul_right fee l.pk
    change c.pk.length * fee + rest ≤ _
    unfold rest
    have : fee = 2 ^ 32 := rfl
    omega
  · obtain ⟨input, fields⟩ := program_input (b := b) l (k := 1) (d := 2) (program := program)
      (by decide) ⟨(by decide : (0x9002 : Word) = 0x9000 + word 2),
        (by decide : (0x9002 : Word) ≠ 0)⟩
      (by change c.pk.drop 2 = program; rw [shape]; rfl) some' rfl rfl
    exact ⟨input, fields, memory_word (k := 18) (by decide),
      (by decide : (spot 55).toNat % 8 = 0 ∧ (spot 55).toNat + 24 * 2 ≤ 2 ^ 64), list_seen,
      .inl ⟨rfl, rfl⟩,
      fun r mem => absurd mem List.not_mem_nil⟩
  · refine (Nat.add_zero _).le.trans (le_trans (program_price (b := b) (ctx := ctx)) ?_)
    change 10002 * fee ≤ 4100000 * fee
    omega

/-- On the example `Execute` agrees with the full Script check for every version-zero witness
program inside P2SH. -/
theorem nested_example {coins : List Coin} {tx : Tx} {coin : Coin} (l : c.Fits)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (push : c.sig = pushEncoding redeem) (lock : isPayToScriptHash c.pk = true)
    (witness : tx.inputWitness c.index = c.items)
    (few : c.items.length ≤ 1000)
    (found : witnessProgram? redeem = some (0, program))
    (p2sh : flags.p2sh = true) (active : flags.witness = true) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    let b := c.nested flags 0 program.length ctx.amount.toBitVec
    Served permissions (library arena) (Returned (b.job ctx fee 0x2000) (dawn 0x3000 rest) link
      (scriptCheck flags coins c.index tx = true) (b.state link)) (b.state link) := by
  intro ctx b
  obtain ⟨shape, low, high⟩ := program_shape found
  have some' : 0 < program.length := by omega
  obtain ⟨size, encoded, -, pushes, -⟩ := FinalToken.nested_shape found
  have parses : Spend.Parses c.sig := Spend.parses_of_isPushOnly (push ▸ pushes)
  have bare : ∀ t ∈ Script.Token.readAll c.sig, Bare t.opcode := by
    rw [push]
    exact push_bare (by omega)
  refine (loop_needs (b := b) (ctx := ctx) l body rfl
    ⟨parses, Spend.parses_of_scriptHash lock⟩).nested_accepts
      (witness_needs l body rfl) (prog := 0xc003) (wit := Scene.table)
      (items := c.things c.items.length) (room := c.items.length) (program := program)
      (more := 0)
      ⟨dawned l parses (.inr bare) (by decide) (by decide) ?_, ⟨rfl, rfl⟩,
        ⟨rfl, rfl⟩, ?_, memory_word (k := 18) (by decide), list_seen,
          (by decide : 48 ≤ 136), ?_⟩
      (fun many => absurd many (Nat.not_lt.mpr (by
        rw [things_length]
        exact few.trans (by decide))))
      ordered (body ▸ l.selected) spent rfl pk (by rw [things_bytes]; exact witness) push lock found
      p2sh active
  · have := Nat.mul_le_mul_right fee l.sig
    change c.sig.length * fee + rest ≤ _
    unfold rest
    have : fee = 2 ^ 32 := rfl
    omega
  · exact program_input (b := b) l (k := 0) (d := 3) (program := program)
      (by decide) ⟨(by decide : (0xc003 : Word) = 0xc000 + word 3),
        (by decide : (0xc003 : Word) ≠ 0)⟩
      (by change c.sig.drop 3 = program; rw [push, encoded, shape]; rfl) some' rfl rfl
  · have := Nat.mul_le_mul_right fee l.pk
    have price := program_price (b := b) (ctx := ctx)
    change c.pk.length * fee + (520 * fee + (programBudget (b.job ctx fee 0x2000) fee 24000 + 0) +
      (arena.strict.charge 24 + (arena.strict.charge 24 + arena.strict.charge 24) + fee +
        arena.strict.charge 96 + arena.strict.charge 24)) + arena.strict.charge 24 + 24000 ≤ rest
    simp only [charge_eq, rest]
    have : fee = 2 ^ 32 := rfl
    omega

end BtcLean.Impl.ISA.RV64.Model
