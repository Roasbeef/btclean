import BtcLean.Impl.ISA.RV64.LoopLaterNested
import BtcLean.Impl.ISA.RV64.ModelLegacy
import BtcLean.Impl.ISA.RV64.ModelWitness
import BtcLean.Impl.ISA.Spend.CandidateParse

/-!
  # The example for later witness versions on RV64

  The theorems about Execute for a witness program of a later version assume facts about the
  machine. The example memory meets them all, for the program as an output script and
  inside P2SH.

  Checked claims:
  * On the example Execute agrees with the full Script check for every such input, with any
    witness in range and without any assumption about the machine.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Spend (parses_nil)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash pushEncoding scriptCheck witnessProgram?)
open BtcLean.Serialize

variable {b : Board} {ctx : SpendContext} {c : Scene} {flags : Script.Flags} {link : Word}
  {n : Nat} {program redeem : List UInt8}

/-- The engine for an output with a witness program of the version `n`. The program lies
behind the first two bytes of the output script. -/
def Scene.native (c : Scene) (flags : Script.Flags) (n size : Nat) (amount : Word) : Board where
  scene := c
  flags := flags
  mark := false
  late := true
  version := n
  prog := 0x9002
  size := size
  amount := amount

/-- The engine for such a program in the redeem script. It lies behind the first three
bytes of the input script. -/
def Scene.nested (c : Scene) (flags : Script.Flags) (n size : Nat) (amount : Word) : Board where
  scene := c
  flags := flags
  mark := true
  late := false
  version := n
  prog := 0xc003
  size := size
  amount := amount

/-- The example has the code of verifyWitnessProgram. -/
theorem verify_code (l : b.scene.Fits) (fee need : Nat) (I : Word → Prop)
    (m : Btcd.RiscV.Memory) (extra : (b.job ctx fee need).extra I m) :
    Linked permissions I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram) :=
  WitnessVerify.linkedMore (linked_granted (b := b) (linked l (by
    delta code
    with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))
    (fun x h => (extra x h).1) fun x h => (extra x h).2

/-- The engine holds the program and the witness of the input. -/
theorem later_input (l : b.scene.Fits) (size : b.size = program.length)
    (place : b.prog ≠ 0 ∧ b.prog.toNat + program.length ≤ 0xa61bf0) :
    LaterInput permissions (spot 0) b.scene.index b.prog program b.version Scene.table
      b.scene.items.length b.scene.items.length granted b.memory where
  input := input_slice l
  fields := ⟨memory_word (k := 49) (by decide),
    size ▸ memory_word (k := 50) (by decide), memory_word (k := 48) (by decide)⟩
  program := ⟨place.1, (Low.held (.inl ⟨Nat.pos_of_ne_zero fun none =>
    place.1 (BitVec.eq_of_toNat_eq none), place.2⟩)).mono fun _ s => ⟨given_readable s, .inl s⟩⟩

/-- On the example Execute agrees with the full Script check for every output with a
witness program of a later version. -/
theorem later_example {coins : List Coin} {tx : Tx} {coin : Coin} (l : c.Fits)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (none : c.sig = []) (found : witnessProgram? c.pk = some (n, program))
    (U : Unstarted flags n program false) (active : flags.witness = true) (amount : Word) :
    Served permissions (library arena)
      (Returned ((c.native flags n program.length amount).job
          ⟨coins.map Coin.output, c.index, tx⟩ fee 0x2000) (dawn 0x3000 rest) link
        (scriptCheck flags coins c.index tx = true)
          ((c.native flags n program.length amount).state link))
      ((c.native flags n program.length amount).state link) := by
  have parses := later_parses found U.1
  have few := (later_shape found U.1).2.2.2
  refine (loop_needs (b := c.native flags n program.length amount) l body rfl
    ⟨by change Spend.Parses c.sig; rw [none]; exact parses_nil, parses⟩).later_accepts
      (verify_code l _ _) (prog := 0x9002) (wit := Scene.table) (n := n) (program := program)
      ⟨dawned l parses (.inr (later_bare found U.1)) (by decide) (by decide) ?_, ⟨rfl, rfl, none⟩,
        ⟨rfl, rfl⟩, later_input l rfl ⟨(by decide : (0x9002 : Word) ≠ 0), by
          change 0x9002 + _ ≤ _
          omega⟩, (by decide : 48 ≤ 136), ?_⟩
      ordered (body ▸ l.selected) spent rfl pk found U active
  · have := Nat.mul_le_mul_right fee l.pk
    change c.pk.length * fee + rest ≤ _
    unfold rest
    have : fee = 2 ^ 32 := rfl
    omega
  · change laterBudget arena.strict ≤ rest
    simp only [laterBudget, charge_eq, rest]
    decide

/-- On the example Execute agrees with the full Script check for every witness program of a
later version inside P2SH. -/
theorem later_nested_example {coins : List Coin} {tx : Tx} {coin : Coin} (l : c.Fits)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (push : c.sig = pushEncoding redeem) (lock : isPayToScriptHash c.pk = true)
    (found : witnessProgram? redeem = some (n, program)) (later : n ≠ 0)
    (p2sh : flags.p2sh = true) (active : flags.witness = true) (amount : Word) :
    Served permissions (library arena)
      (Returned ((c.nested flags n program.length amount).job
          ⟨coins.map Coin.output, c.index, tx⟩ fee 0x2000) (dawn 0x3000 rest) link
        (scriptCheck flags coins c.index tx = true)
          ((c.nested flags n program.length amount).state link))
      ((c.nested flags n program.length amount).state link) := by
  have small : redeem.length ≤ 520 := by
    have := (Spend.witnessProgram_shape found).1
    omega
  have few := (later_shape found later).2.2.2
  have parses : Spend.Parses c.sig := by
    rw [push]
    obtain ⟨op, tail, eq, _, read⟩ := Script.read_pushEncoding small
    rw [eq]
    exact (Spend.parses_cons _ _).mpr ⟨_, _, read, parses_nil⟩
  have bare : ∀ t ∈ Script.Token.readAll c.sig, Bare t.opcode := by
    rw [push]
    exact push_bare small
  refine (loop_needs (b := c.nested flags n program.length amount) l body rfl
    ⟨parses, Spend.parses_of_scriptHash lock⟩).later_nested_accepts
      (verify_code l _ _) (prog := 0xc003) (wit := Scene.table) (n := n) (program := program)
      (big := 24000)
      ⟨dawned l parses (.inr bare) (by decide) (by decide) ?_, ⟨rfl, rfl⟩,
        ⟨rfl, rfl⟩, later_input l rfl ⟨(by decide : (0xc003 : Word) ≠ 0), by
          change 0xc003 + _ ≤ _
          omega⟩,
        memory_word (k := 18) (by decide), list_seen, (by decide : 48 ≤ 136), fun n le => ?_, ?_⟩
      ordered (body ▸ l.selected) spent rfl pk push lock found ⟨later, fun _ _ => nofun⟩ p2sh active
  · have := Nat.mul_le_mul_right fee l.sig
    change c.sig.length * fee + rest ≤ _
    unfold rest
    have : fee = 2 ^ 32 := rfl
    omega
  · change arena.strict.charge (24 * n) ≤ 24000
    rw [charge_eq]
    omega
  · have := Nat.mul_le_mul_right fee l.pk
    change c.pk.length * fee + (520 * fee + laterBudget arena.strict +
      (arena.strict.charge 24 + (arena.strict.charge 24 + arena.strict.charge 24) + fee +
        arena.strict.charge 96 + arena.strict.charge 24)) + arena.strict.charge 24 + 24000 ≤ rest
    simp only [laterBudget, charge_eq, rest]
    have : fee = 2 ^ 32 := rfl
    omega

end BtcLean.Impl.ISA.RV64.Model
