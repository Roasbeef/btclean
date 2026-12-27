import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.X86.LoopLaterNested
import BtcLean.Impl.ISA.X86.LoopLaterRun
import BtcLean.Impl.ISA.X86.LoopProgramGuarded
import BtcLean.Impl.ISA.X86.LoopProgramLibrary
import BtcLean.Impl.ISA.X86.ModelGuarded
import BtcLean.Impl.ISA.X86.ModelNativeFacts
import BtcLean.Impl.ISA.X86.ModelNested

/-!
  # The example for later witness versions on x86-64

  The theorems about Execute for a witness program of a later version have many assumptions
  about the machine. The example memory meets them all, for the program as an output script
  and inside P2SH. The engine differs from the one for version zero only in the version.

  Checked claims:
  * On the example Execute returns nil if and only if `scriptCheck` accepts the input, for
    every witness program of the versions 1 to 16 for which the flags do not start Taproot. No
    assumption about the machine is left.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script
open BtcLean.Serialize

/-- The words `E` of an engine, but with a witness program of the version `n`. -/
def versioned (E : Nat → Word) (n k : Nat) : Word :=
  if k = 48 then word n else E k

/-- The memory at the entry of Execute for an output script with a program of the version
`n`. -/
def laterBoard (body : TxBody) (i : Nat) (input : TxIn) (pk : List UInt8)
    (items : List (List UInt8)) (flags : Script.Flags) (amount : Word) (n : Nat) : Memory :=
  ground (versioned (nativeWord (laden body i input pk items) flags i pk.length amount) n)
    (laden body i input pk items)

/-- The memory at the entry of Execute for such a program inside P2SH. -/
def laterNestedBoard (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (flags : Script.Flags) (amount : Word) (n : Nat) : Memory :=
  ground (versioned (nestedWord (laden body i input pk items sig) flags i sig.length pk.length
    amount) n) (laden body i input pk items sig)

variable {body : TxBody} {i left right n cap : Nat} {input : TxIn}
  {sig pk redeem program : List UInt8} {items : List (List UInt8)} {amount prog text : Word}
  {flags : Script.Flags} {f : Flags} {base : Memory} {E : Nat → Word} {mark : Bool}

/-- The version is none of the common words. -/
theorem Wired.at_version (e : Wired E base i left right mark amount) :
    Wired (versioned E n) base i left right mark amount where
  head k lt := (ite_eq_right (by omega)).trans (e.head k lt)
  index := e.index
  mark := e.mark
  cache := e.cache
  hashes := e.hashes
  room := e.room
  amount := e.amount
  first := e.first
  second := e.second

/-- The version is none of the words at the start of a script. -/
theorem Dawning.at_version {k : Nat} (d : Dawning E flags k text cap) :
    Dawning (versioned E n) flags k text cap where
  flags := d.flags
  scripts := d.scripts
  index := d.index
  token := d.token
  position := d.position
  main := d.main
  alt := d.alt
  zero := by
    have := d.zero
    simp only [blanks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at this ⊢
    exact this

/-- The engine holds the program of the version `n` and the witness of the input. -/
theorem Wired.later (e : Wired E (laden body i input pk items sig) i sig.length pk.length mark
      amount) (l : Fits body i input sig pk) (r : Room ledge items)
    (many : items.length ≤ 1000) (few : items.flatten.length ≤ 2 ^ 40)
    (found : E 49 = prog ∧ E 50 = word program.length)
    (place : 0x1000 ≤ prog.toNat ∧ prog.toNat + program.length ≤ 0xf000) :
    LaterInput permissions (spot 0) i prog program n ledge items.length items.length granted
      (ground (Model.versioned E n) (laden body i input pk items sig)) where
  input := by
    have := ((e.at_version (n := n)).witness l r many few (prog := 1) (program := []) (by decide)
      (by decide) ⟨⟨by decide, fun j lt => absurd lt (Nat.not_lt_zero j)⟩,
        fun j lt => absurd lt (Nat.not_lt_zero j)⟩).sliced
    rwa [WitnessFixture.things_length] at this
  fields := ⟨(ground_word (k := 49) (by decide)).trans found.1,
    (ground_word (k := 50) (by decide)).trans found.2, ground_word (k := 48) (by decide)⟩
  program := ⟨fun zero => absurd (zero ▸ place.1) (by decide), (Low.stored (.inl (by omega))).mono
    fun _ h => ⟨h.1, settled_granted (stored_settled h.2)⟩⟩

/-- The bound for the heap of one opcode. -/
private def toll : Nat := 2 ^ 30 + 100

/-- What the run needs besides the opcodes of the first script. -/
private def reserve : Nat := 10546 * toll + 100000

/-- One opcode of the example costs at most `toll`. -/
private theorem dear : ∀ n ≤ 29, 2 ^ 30 + (heap.charge n + heap.charge 24) ≤ toll := fun n few => by
  have := heap_charge n
  have := heap_charge 24
  unfold toll
  omega

/-- btcd's Execute agrees with the Script rule on every spend of an output with a witness
program of a later version that fits in the example. -/
theorem later_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (n, program)) (U : Unstarted flags n program false)
    (active : flags.witness = true) (many : (tx.inputWitness i).length ≤ 1000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    Served permissions (Services.loopLibrary arena)
      (PayToHash.Verdict site (scriptCheck flags coins i tx))
      (executing f (laterBoard tx.body i input pk (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec n)) := by
  obtain ⟨shape, -, -, high⟩ := later_shape found U.1
  have long : pk.length = program.length + 2 := by rw [shape]; rfl
  have l := fits_of bounds selected left (Nat.zero_le _) (by omega : pk.length ≤ 10000)
  have r := ledge_room (many.trans (by decide)) few
  have c24 := heap_charge 24
  have rich : laterBudget heap ≤ reserve := by
    unfold reserve laterBudget
    omega
  have old := native_wired (base := laden tx.body i input pk (tx.inputWitness i))
    (flags := flags) (i := i) (n := pk.length)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
  have given := old.later (sig := []) (n := n) (prog := 0x9002) (program := program) l r
    many few
    ⟨rfl, congrArg word (by omega)⟩ ⟨by decide, by change 0x9002 + _ ≤ _; omega⟩
  have e := old.at_version (n := n)
  have facts := e.facts (ctx := ⟨coins.map Coin.output, i, tx⟩) (sig := [])
    (pl := sceneAt 1 0x9000 pk.length) l r few rfl (UInt64.ofBitVec_toBitVec _) rfl rfl rfl
  have called : Called ((programJob permissions heap flags ⟨coins.map Coin.output, i, tx⟩
      (sceneAt 1 0x9000 pk.length) (pair [] pk) toll (2200 + 248) 0 False).script (pair [] pk) 1)
      (dawn 2704 reserve) 0x400000 (executing f (laterBoard tx.body i input pk
        (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec n)) := by
    refine entered native_dawning.at_version (laden_guard l r)
      (e.listed (sig := []) l r 1 (by decide)) _ (later_parses found U.1)
      (fun t mem => ⟨rfl, .inr (later_bare found U.1 t mem)⟩)
      (by decide : 2448 + 256 ≤ 2704) (by decide) carried ?_ facts.unhashed
    refine le_trans ?_ ground_room.ge
    have : pk.length * toll ≤ 42 * toll := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add_right this reserve).trans ?_
    decide
  refine (execute_later_accepts (S := pair [] pk) (pl := sceneAt 1 0x9000 pk.length)
    (base := 2 ^ 30) (F := toll) (need := 2200) (w := dawn 2704 reserve) (i := i)
    (prog := 0x9002) (wit := ledge) (count := (tx.inputWitness i).length)
    (room := (tx.inputWitness i).length)
    (Services.loop_services usable 0).guarded (Services.program_services usable 0).guarded
    Services.wire_services.guarded (Services.loop_services usable 0).guarded.sums rfl rfl rfl ?_
      dear
    ordered selected spent left.symm right.symm rfl found U active ⟨rfl, rfl⟩ (by decide) rich
    ?_ called).mono fun t done => ?_
  · refine fun version pl' script ecdsa vm small =>
      prices rfl rfl bounds (fun I m h => ?_) small le_rfl le_rfl
    have := h.whole.inputs.spend.body
    rw [← vm] at this
    exact this.symm
  · exact given
  refine ⟨done.run.pc, done.run.stack, ?_⟩
  have := done.verdict
  cases eq : scriptCheck flags coins i tx <;> simp_all

/-- btcd's Execute agrees with the Script rule on every spend of a witness program of a later
version inside P2SH that fits in the example. The input script is the push of the redeem
script. -/
theorem later_nested_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = pushEncoding redeem)
    (right : coin.output.scriptPubKey.code.val = pk)
    (lock : isPayToScriptHash pk = true) (found : witnessProgram? redeem = some (n, program))
    (later : n ≠ 0) (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (many : (tx.inputWitness i).length ≤ 1000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    Served permissions (Services.loopLibrary arena)
      (PayToHash.Verdict site (scriptCheck flags coins i tx))
      (executing f (laterNestedBoard tx.body i input (pushEncoding redeem) pk
        (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec n)) := by
  obtain ⟨shape, -, -, high⟩ := later_shape found later
  have size : redeem.length = program.length + 2 := by rw [shape]; rfl
  have long : (pushEncoding redeem).length = program.length + 3 := by
    rw [pushEncoding, ite_eq_left (by omega : redeem.length < 0x4c), List.length_cons, size]
  have short : pk.length ≤ 10000 := by
    obtain ⟨tail, eq, length⟩ := scriptHash_head lock
    rw [eq, List.length_cons, List.length_cons, length]
    decide
  have l := fits_of bounds selected left (by omega) short
  have r := ledge_room (many.trans (by decide)) few
  have c24 := heap_charge 24
  have c96 := heap_charge 96
  have copy : ∀ n ≤ 1000, heap.charge (24 * n) ≤ 30000 := fun n few => by
    have := heap_charge (24 * n)
    omega
  have rich (F : Nat) : laterNestedBudget heap F 30000 ≤ 10546 * F + 100000 := by
    unfold laterNestedBudget laterBudget
    omega
  have old := nested_wired (base := laden tx.body i input pk (tx.inputWitness i)
    (pushEncoding redeem)) (flags := flags) (i := i) (left := (pushEncoding redeem).length)
    (right := pk.length)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
  have given := old.later (n := n) (prog := 0xc003) (program := program) l r many few
    ⟨rfl, congrArg word (by omega)⟩ ⟨by decide, by change 0xc003 + _ ≤ _; omega⟩
  have e := old.at_version (n := n)
  have facts := e.facts (ctx := ⟨coins.map Coin.output, i, tx⟩)
    (pl := sceneAt 0 0xc000 (pushEncoding redeem).length)
    l r few rfl (UInt64.ofBitVec_toBitVec _) rfl rfl rfl
  have small : redeem.length ≤ 520 := by omega
  have called : Called ((programJob permissions heap flags ⟨coins.map Coin.output, i, tx⟩
      (sceneAt 0 0xc000 (pushEncoding redeem).length) (pair (pushEncoding redeem) pk) toll
      (2200 + 248) 1 False).script (pair (pushEncoding redeem) pk) 0)
      (dawn 2704 reserve) 0x400000 (executing f (laterNestedBoard tx.body i input
        (pushEncoding redeem) pk (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec n)) := by
    refine entered nested_dawning.at_version (laden_guard l r) (e.listed l r 0 (by decide)) _
      (Spend.parses_of_isPushOnly (push_only small))
      (fun t mem => ⟨rfl, .inr (push_bare small t mem)⟩)
      (by decide : 2448 + 256 ≤ 2704) (by decide) carried ?_ facts.unhashed
    refine le_trans ?_ ground_room.ge
    have : (pushEncoding redeem).length * toll ≤ 43 * toll := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add_right this reserve).trans ?_
    decide
  refine (execute_later_nested_accepts (S := pair (pushEncoding redeem) pk)
    (pl := sceneAt 0 0xc000 (pushEncoding redeem).length)
    (base := 2 ^ 30) (F := toll) (need := 2200) (c := 30000) (w := dawn 2704 reserve)
    (i := i) (prog := 0xc003) (wit := ledge) (count := (tx.inputWitness i).length)
    (room := (tx.inputWitness i).length)
    (Services.loop_services usable 0).guarded (Services.program_services usable 0).guarded
    rfl rfl rfl ?_ dear copy ordered selected spent left.symm right.symm rfl lock found later p2sh
    active ⟨rfl, rfl⟩ (by decide) (rich toll) ?_ ?_ called).mono fun t done => ?_
  · refine fun version pl' script ecdsa vm small =>
      prices rfl rfl bounds (fun I m h => ?_) small le_rfl le_rfl
    have := h.whole.inputs.spend.body
    rw [← vm] at this
    exact this.symm
  · exact given
  · exact (ground_word (k := 18) (by decide)).trans e.room
  refine ⟨done.run.pc, done.run.stack, ?_⟩
  have := done.verdict
  cases eq : scriptCheck flags coins i tx <;> simp_all

end BtcLean.Impl.ISA.X86.Model
