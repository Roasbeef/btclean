import BtcLean.Impl.ISA.X86.EngineNativeVerdict
import BtcLean.Impl.ISA.X86.ModelEngineSpends
import BtcLean.Impl.ISA.X86.ModelManyItems
import BtcLean.Impl.ISA.X86.ModelNativeRun
import BtcLean.Impl.ISA.X86.ModelWitnessCaller

/-!
  # btcd's NewEngine and Execute on concrete P2WPKH and P2WSH spends on x86-64

  Both calls run in one memory with the linked program, any transaction and any witness that
  fit, and a runtime that answers all requests. So the premises of the theorem for native
  witness programs hold together.

  Checked claims:
  * From the entry of NewEngine to the return of Execute, btcd agrees with the full Script
    check on every spend of an output with a version-zero witness program and at most
    4,000,000 witness items.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk program : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {given : Given}

/-- The bound for the heap of one opcode with its error. -/
def levy : Nat := 2 ^ 30 + 128

/-- The heap for everything that follows the locking script. A tapscript needs the largest part: its
budget allows 80,002 signature checks, and each check can hash an annex of 4,000,000 bytes. -/
def purse : Nat := 9 * 10 ^ 13

/-- A request takes at most seven bytes more than it asks for. -/
theorem charged (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- A byte of the linked program is an input, and the witness does not change it. -/
theorem stocked_root (r : Room ledge items) {x : Word} (h : Rooted x) :
    Lasting Relied old x ∧
      stocked body i input sig pk items given x = start body i input sig pk x :=
  ⟨lasting_relied (rooted_lasting h), stocked_same r (by have := h.2.1; omega)
    (.inr (by have := h.1; omega))⟩

/-- The linked program and the library of the example meet the premises about Execute. A call of
the library may use `d` bytes of the stack. -/
theorem witness_supplies_at (d : Nat) (enough : 1192 ≤ d) (l : Fits body i input sig pk)
    (r : Room ledge items) :
    Supplies permissions linkedLibrary heap (seat (2704 + d))
        ⟨d, 32, 0, 32, 0, 0, 32⟩ (Lasting Relied old) (stocked body i input sig pk items given) body
        (2 ^ 30) levy (2200 + d) ∧
      WitnessSupplies permissions linkedLibrary heap ⟨d, 32, 0, 32, 0, 0, 32⟩
        (Lasting Relied old) (stocked body i input sig pk items given) := by
  have same : ∀ x, Rooted x → Lasting Relied old x ∧
      stocked body i input sig pk items given x = start body i input sig pk x :=
    fun _ => stocked_root r
  exact ⟨{
    image := (loop_image_root l).steady same
    runtime := services enough
    price := fun j perms heapAt whole small deep rich =>
      prices_at d heapAt perms l.bounds whole small deep rich
    more := fun n few => by
      have := charged n
      have := charged 24
      unfold levy
      omega
    deep := by change 2200 + d + 504 ≤ 2704 + d; omega }, {
    image := (first_image_root l).steady same
    digest := (witness_image_root l).steady same
    verify := (program_image_root l).steady same
    calls := (Services.program_services usable d).guarded.joined walled user
    wires := Services.wire_services.guarded.joined walled user
    sums := (services enough).sums }⟩

/-- The same for calls that use no more of the stack. -/
theorem witness_supplies (l : Fits body i input sig pk) (r : Room ledge items) :
    Supplies permissions linkedLibrary heap (seat (2704 + reach))
        ⟨reach, 32, 0, 32, 0, 0, 32⟩ (Lasting Relied old)
        (stocked body i input sig pk items given) body (2 ^ 30) levy (2200 + reach) ∧
      WitnessSupplies permissions linkedLibrary heap ⟨reach, 32, 0, 32, 0, 0, 32⟩
        (Lasting Relied old) (stocked body i input sig pk items given) :=
  witness_supplies_at reach (by decide) l r

/-- NewEngine returns an engine with a witness program at a known address, and then Execute
returns with the verdict `ok`. All steps start from the first memory with the witness. -/
def WitnessChecks (hash : Bool) (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (amount : Word) (flags : Script.Flags) (f : Flags) (ok : Bool) :
    Prop :=
  ∃ s g, Built hash permissions Relied respond old tls (spot 0) (spot 55) (spot 61) (spot 3070)
      (asking flags i pk amount) f (stocked body i input sig pk items .none) 0xc000
      (word sig.length) (word sig.length) s (some g) ∧
    Served permissions linkedLibrary (Judged old 0x400000 ok) (invoke s 0x400000)

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
spend of an output with a version-zero witness program that fits in the example. The witness
script and the items can be anything. -/
theorem engine_native_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (0, program)) (active : flags.witness = true)
    (both : flags.p2sh = true) (many : (tx.inputWitness i).length ≤ 4000000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    WitnessChecks false tx.body i input [] pk (tx.inputWitness i)
      (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec flags f
      (scriptCheck flags coins i tx) := by
  obtain ⟨shape, -, high⟩ := Loop.program_shape found
  have size : pk.length = program.length + 2 := by rw [shape]; rfl
  have l := fits_of bounds selected left (Nat.zero_le _) (by omega : pk.length ≤ 10000)
  have r := ledge_room many few
  have parses : Spend.Parses pk := by
    have left := Loop.evalList_program (ctx := ⟨flags, .base, SpendContext.signatureChecker
      ⟨coins.map Coin.output, i, tx⟩ none none, []⟩) (stack := []) found (by decide)
    rw [Loop.evalList] at left
    split at left
    · cases left
    · rename_i run
      exact Spend.parses_of_run run
  have h := witness_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (cache := WitnessFixture.cache ledge) (sc := 0)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
    (depth := 2704 + reach) (n := 10000 * levy + purse) (given := .none) l r rfl
    Spend.parses_nil parses
    (fun _ => both) rfl (by decide) (by decide)
  obtain ⟨g, more⟩ := witness_supplies (given := .none) l r
  have rich : 10000 * levy + 4 * heap.charge 24 + WitnessStart.startCost heap (2 * levy) spares ≤
      purse := by
    have := charged 24
    have := charged 96
    unfold WitnessStart.startCost spares levy purse
    omega
  obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.native_spends g more
    (stocked_arguments l r few rfl rfl (UInt64.ofBitVec_toBitVec _)) (stocked_hashes r few 0)
    (witness_fetch r) copy_cheap (fun _ => long_witness (stocked_few r)) rich ordered selected
    spent left right found active
    (by change (0x9000 : Word) ≠ 0; decide) (C := fun _ _ x => x = 0) (held := fun _ _ _ => rfl)
    (checks := fun K heap _ => (g.runtime.signing K heap).checks)
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ :=
    built_place (stocked_used l r) ret fun _ => relied_busy
  exact ⟨s, _, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
