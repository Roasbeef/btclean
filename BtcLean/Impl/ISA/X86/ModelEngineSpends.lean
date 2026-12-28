import BtcLean.Impl.ISA.X86.LoopGuarded
import BtcLean.Impl.ISA.X86.LoopModelImage
import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.ModelLibrary
import BtcLean.Impl.ISA.X86.ModelRedeemStack

/-!
  # btcd's NewEngine and Execute on concrete spends on x86-64

  Checked claims: from one memory, one heap and one library, NewEngine returns an
  engine, and Execute on this engine returns a nil error if and only if
  `scriptCheck` accepts the input. This holds for all P2SH spends with a push-only
  input script, without a witness and without a nested witness program. It also
  holds for all spends in which neither the P2SH rule nor the witness rule takes
  part. No assumption about the machine is left.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Bare)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags}
  {f : Flags} {coins : List Coin} {tx : Tx} {coin : Coin}

/-- The bound for the heap of one opcode with its error. -/
private def dues : Nat := 2 ^ 30 + 128

private theorem charge_le (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- The linked program and the library of the example meet the premises about
Execute. -/
theorem supplies (l : Fits body i input sig pk) :
    Supplies permissions linkedLibrary heap (seat (2704 + reach))
      ⟨reach, 32, 0, 32, 0, 0, 32⟩ (Lasting live old)
      (start body i input sig pk) body (2 ^ 30) dues (2200 + reach) where
  image := loop_image l
  runtime := services (by decide)
  price j perms heapAt whole small deep rich :=
    prices_at reach heapAt perms l.bounds whole small deep rich
  more n few := by
    have := charge_le n
    have := charge_le 24
    unfold dues
    omega
  deep := le_rfl

private theorem reserve_fits :
    543 * dues + heap.charge 96 + 6 * heap.charge 24 + 30000 ≤ 543 * dues + 50000 := by
  have := charge_le 24
  have := charge_le 96
  generalize 543 * dues = most
  omega

/-- NewEngine returns an engine at a known address, and then Execute returns with
the verdict `ok`. All steps start from the first memory of the example. -/
def Checks (hash : Bool) (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (flags : Script.Flags) (f : Flags) (ok : Bool) : Prop :=
  ∃ s, Built hash permissions live respond old tls (spot 0) (spot 55) (spot 61) (spot 3070)
      (registers flags i pk) f (start body i input sig pk) 0xc000 (word sig.length)
      (word sig.length) s ∧
    Served permissions linkedLibrary (Judged old 0x400000 ok) (invoke s 0x400000)

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script
check on every P2SH spend that fits in the example. The input script has only
pushes. Under the witness rule the witness is empty, and the last push is no
witness program. -/
theorem engine_redeem_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (size : sig.length ≤ 10000) (push : isPushOnly sig = true)
    (lock : isPayToScriptHash pk = true) (active : flags.p2sh = true)
    (plain : flags.witness = true → tx.inputWitness i = [] ∧
      witnessProgram? (FinalData.last sig).data = none) :
    Checks true tx.body i input sig pk flags f (scriptCheck flags coins i tx) := by
  obtain ⟨tail, eq, length⟩ := Loop.scriptHash_head lock
  have short : pk.length ≤ 10000 := by
    rw [eq, List.length_cons, List.length_cons, length]
    decide
  have l := fits_of bounds selected left size short
  have h := engine_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (depth := 2704 + reach) (n := 10000 * dues + (543 * dues + 50000)) l rfl
    (Spend.parses_of_isPushOnly push) (Spend.parses_of_scriptHash lock)
    (fun _ => active) (fun on => (plain on).1) (by decide) (by unfold dues; decide)
  obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.redeems (c := 30000) (supplies l)
    ((Services.redeem_services usable reach).guarded.joined walled user) (first_image l)
    (fun n few => (charge_le _).trans (by omega)) reserve_fits ordered selected spent left right
    push lock active fun on => ⟨(plain on).1, (plain on).2, redeem_stack l⟩
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := built_place (start_used l) ret
  exact ⟨s, ret, run⟩

/-- The same for every spend in which neither the P2SH rule nor the witness rule
takes part. Both scripts parse, as btcd demands. -/
theorem engine_spend_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (size : sig.length ≤ 10000 ∧ pk.length ≤ 10000) (some' : sig ≠ [] ∨ pk ≠ [])
    (parsed : Spend.Parses sig ∧ Spend.Parses pk) (bare : Bare flags pk (tx.inputWitness i))
    (paired : flags.witness = true → flags.p2sh = true) :
    Checks false tx.body i input sig pk flags f (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left size.1 size.2
  have h := engine_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (depth := 2704 + reach) (n := 10000 * dues + (10000 * dues + 100)) l rfl parsed.1 parsed.2
    paired (fun on => (bare.2.resolve_left fun off => absurd (off.symm.trans on) (by decide)).2)
    (by decide) (by decide)
  have c24 := charge_le 24
  obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.spends (supplies l) (by omega) ordered selected
    spent left right some' bare
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := built_place (start_used l) ret
  exact ⟨s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
