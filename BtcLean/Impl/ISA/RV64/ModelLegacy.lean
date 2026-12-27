import BtcLean.Impl.ISA.RV64.LoopInput
import BtcLean.Impl.ISA.RV64.ModelPrices

/-!
  # The assumptions about btcd's script loop on RV64 can hold together

  The theorem about Execute assumes facts about the code, the stack, the engine,
  the heap and the library calls. If two of them contradicted each other, the
  theorem would say nothing. This module gives one memory, one heap and one
  library that meet them all, for every input without a witness program.

  Checked claims:
  * The example meets all assumptions, for any transaction in range, any flags and
    any two scripts that parse.
  * So on the example Execute agrees with the full Script check for every such
    legacy or P2SH input, without any assumption about the machine.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Script (SpendContext eval isPayToScriptHash isPushOnly scriptCheck
  witnessProgram?)
open BtcLean.Serialize

variable {b : Board} {ctx : SpendContext} {c : Scene} {flags : Script.Flags} {link : Word}

/-- The engine for an input without a witness program. -/
def Scene.board (c : Scene) (flags : Script.Flags) (amount : Word) : Board where
  scene := c
  flags := flags
  mark := flags.p2sh && isPayToScriptHash c.pk
  late := c.sig.isEmpty
  version := 0
  prog := 0
  size := 0
  amount := amount

/-- The heap that is left after the first script. -/
def rest : Nat := 4100000 * fee

/-- The engine starts at the first script that is not empty. -/
theorem first_next (late : b.late = b.scene.sig.isEmpty) : b.first = nextIndex b.pair 0 2 := by
  unfold Board.first nextIndex
  change (bif b.late then 1 else 0) = if 0 < 2 ∧ b.scene.sig = [] then 0 + 1 else 0
  rw [late]
  by_cases none : b.scene.sig = []
  · simp [none]
  · simp [none]

/-- The rows of the list are inputs. -/
theorem list_seen : Span (Multisig.Seen permissions granted) (spot 55) 48 :=
  reach (by decide) fun x lo hi => .inr (.inl (by
    have at_ : (spot 55).toNat = 0x40001b8 := by decide
    omega))

/-- The first script is short. -/
theorem first_short (l : b.scene.Fits) : (b.pair b.first).1.length ≤ 10000 := by
  unfold Board.pair
  split
  · exact l.sig
  · exact l.pk

/-- The example is at the call of Execute for an input. -/
theorem input_call (l : c.Fits) (some' : c.sig = [] → c.pk ≠ [])
    (parses : Spend.Parses c.sig ∧ Spend.Parses c.pk) (amount : Word) :
    InputCall ((c.board flags amount).job ctx fee 0x2000) (c.board flags amount).pair
      (dawn 0x3000 rest) link 24000 ((c.board flags amount).state link) where
  called := by
    have := first_next (b := c.board flags amount) rfl
    rw [← this]
    refine dawned l ?_ (.inl rfl) (by decide) (by decide) ?_
    · unfold Board.pair
      split
      · exact parses.1
      · exact parses.2
    have := Nat.mul_le_mul_right fee (first_short (b := c.board flags amount) l)
    unfold rest
    have : fee = 2 ^ 32 := rfl
    omega
  list := ⟨rfl, rfl, some'⟩
  fresh := ⟨rfl, rfl⟩
  plain := memory_word (k := 49) (by decide)
  cap := memory_word (k := 18) (by decide)
  records := list_seen
  top := (by decide : 48 ≤ 136)
  copy n le := by
    change arena.strict.charge (24 * n) ≤ 24000
    rw [charge_eq]
    omega
  rich := by
    have := Nat.mul_le_mul_right fee l.pk
    change c.pk.length * fee + (520 * fee + 3 * arena.strict.charge 24 +
      (arena.strict.charge 24 + (arena.strict.charge 24 + arena.strict.charge 24) + fee +
        arena.strict.charge 96 + arena.strict.charge 24)) + arena.strict.charge 24 + 24000 ≤ rest
    simp only [charge_eq, rest]
    have : fee = 2 ^ 32 := rfl
    omega

/-- On the example Execute agrees with the full Script check for every legacy or
P2SH input without a witness program. -/
theorem legacy_example {coins : List Coin} {tx : Tx} {coin : Coin} (l : c.Fits)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (some' : c.sig = [] → c.pk ≠ []) (parses : Spend.Parses c.sig ∧ Spend.Parses c.pk)
    (push : (flags.p2sh && isPayToScriptHash c.pk) = true → isPushOnly c.sig = true)
    (bare : flags.witness = false ∨ tx.inputWitness c.index = [] ∧ witnessProgram? c.pk = none ∧
      (isPayToScriptHash c.pk = true → ∀ redeem rest, eval flags .base
        (SpendContext.signatureChecker ⟨coins.map Coin.output, c.index, tx⟩ none none) 0 c.sig [] =
          .ok (redeem :: rest) → witnessProgram? redeem = none)) (amount : Word) :
    Served permissions (library arena)
      (Returned ((c.board flags amount).job ⟨coins.map Coin.output, c.index, tx⟩ fee 0x2000)
        (dawn 0x3000 rest) link (scriptCheck flags coins c.index tx = true)
          ((c.board flags amount).state link)) ((c.board flags amount).state link) := by
  refine (loop_needs (b := c.board flags amount) l body rfl parses).accepts
    (input_call l some' parses amount) ordered (body ▸ l.selected) spent rfl pk ?_ push bare
  change (bif flags.p2sh && isPayToScriptHash c.pk then 1 else 0 : Word) =
    if flags.p2sh && isPayToScriptHash c.pk then 1 else 0
  cases flags.p2sh && isPayToScriptHash c.pk <;> rfl

end BtcLean.Impl.ISA.RV64.Model
