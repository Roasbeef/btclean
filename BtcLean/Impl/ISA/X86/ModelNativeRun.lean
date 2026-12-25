import BtcLean.Impl.ISA.X86.LoopNativeRun
import BtcLean.Impl.ISA.X86.LoopProgramGuarded
import BtcLean.Impl.ISA.X86.LoopProgramLibrary
import BtcLean.Impl.ISA.X86.ModelGuarded
import BtcLean.Impl.ISA.X86.ModelNativeFacts

/-!
  # btcd's Execute on concrete P2WPKH and P2WSH spends on x86-64

  The theorem about witness programs has many assumptions about the machine. Here all of them
  hold at once, for one memory, one heap and one library. The memory holds the whole program,
  any transaction of moderate size, the witness of the input and the engine of btcd for the
  input. The witness script can be any script.

  Checked claims:
  * On this memory Execute returns nil if and only if `scriptCheck` accepts the input. No
    assumption about the machine is left.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script
open BtcLean.Serialize

variable {i : Nat} {input : TxIn} {pk program : List UInt8} {items : List (List UInt8)}
  {flags : Script.Flags} {f : Flags} {ctx : SpendContext} {amount : Word}

/-- The opcodes of the output script are pushes. -/
private theorem program_bare (rules : Context) (found : witnessProgram? pk = some (0, program)) :
    Spend.Parses pk ∧ ∀ t ∈ Token.readAll pk, ISA.Loop.Bare t.opcode := by
  obtain ⟨shape, -, high⟩ := program_shape found
  have len : (UInt8.ofNat program.length).toNat = program.length := by
    simp only [UInt8.toNat_ofNat']
    omega
  have first : Token.read 0 (UInt8.ofNat program.length :: program) =
      some (⟨0, []⟩, UInt8.ofNat program.length :: program) := rfl
  have all : Token.readAll pk = [⟨0, []⟩, ⟨UInt8.ofNat program.length, program⟩] := by
    rw [shape, Token.readAll_of_read_some first,
      Token.readAll_of_read_some (read_directPush (by omega)), Token.readAll]
  constructor
  · have left := evalList_program (ctx := rules) (stack := []) found (by decide)
    rw [evalList] at left
    split at left
    · cases left
    · rename_i run
      exact Spend.parses_of_run run
  rw [all]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨.inl (by decide), .inl (by rw [len]; omega)⟩

/-- The bound for the heap of one opcode. -/
private def toll : Nat := 2 ^ 30 + 100

/-- What the run needs besides the opcodes of the output script. -/
private def reserve : Nat := 10003 * toll + 50000

/-- The limit of the goroutine is zero. -/
private theorem native_guard (l : Fits ctx.tx.body i input [] pk) (r : Room ledge items) :
    readLE (laden ctx.tx.body i input pk items) (thread + 16) 8 = 0 := by
  have low : Low (thread + 16) 8 := by unfold Low; decide
  refine (read_steady (J := granted) (low.root (by decide) (by decide)) fun x h => ?_).trans
    (word_loaded l (field_mem (by simp [fields])))
  have := rooted_native (body := ctx.tx.body) (i := i) (input := input) (pk := pk)
    (E := fun _ => 0) r h
  exact ⟨this.1, (stored_same (.inl ⟨h.2.1.trans (by decide), h.2.2⟩)).symm.trans this.2⟩

/-- The fixed facts of the spend hold in the example. -/
private theorem native_facts (l : Fits ctx.tx.body i input [] pk) (r : Room ledge items)
    (few : items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (value : UInt64.ofBitVec amount = ctx.amount) :
    ProgramInputs permissions ctx (sceneAt 1 0x9000 pk.length) (pair [] pk) granted
      (nativeBoard ctx.tx.body i input pk items flags amount) := by
  obtain ⟨loop, image, digest, verify⟩ := native_images (i := i) (input := input)
    (E := nativeWord (laden ctx.tx.body i input pk items) flags i pk.length amount) l r
  exact {
    inputs := {
      image := loop
      spend := native_spending l r index
      entry := native_listed l r }
    image := image
    digest := digest
    verify := verify
    given := native_given r few value }

/-- btcd's Execute agrees with the Script rule on every spend of an output with a version-zero
witness program that fits in the example. -/
theorem native_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (0, program)) (active : flags.witness = true)
    (many : (tx.inputWitness i).length ≤ 1000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    Served permissions (Services.loopLibrary arena)
      (PayToHash.Verdict site (scriptCheck flags coins i tx))
      (executing f (nativeBoard tx.body i input pk (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)) := by
  obtain ⟨shape, -, high⟩ := program_shape found
  have long : pk.length = program.length + 2 := by rw [shape]; rfl
  have l := fits_of bounds selected left (Nat.zero_le _) (by omega : pk.length ≤ 10000)
  have r := ledge_room many few
  have c24 := heap_charge 24
  have c96 := heap_charge 96
  have more : ∀ n ≤ 29, 2 ^ 30 + (heap.charge n + heap.charge 24) ≤ toll := fun n few => by
    have := heap_charge n
    unfold toll
    omega
  have copy : ∀ n ≤ 1000, heap.charge (24 * n) ≤ 30000 := fun n few => by
    have := heap_charge (24 * n)
    omega
  have rich : 10000 * toll + 4 * heap.charge 24 +
      WitnessStart.startCost heap (2 * toll) 30000 ≤ reserve := by
    unfold reserve WitnessStart.startCost
    omega
  have facts := native_facts (ctx := ⟨coins.map Coin.output, i, tx⟩) (flags := flags) l r few rfl
    (UInt64.ofBitVec_toBitVec _)
  obtain ⟨parses, bare⟩ := program_bare
    ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none, []⟩ found
  have called : Called ((programJob permissions heap flags ⟨coins.map Coin.output, i, tx⟩
      (sceneAt 1 0x9000 pk.length) (pair [] pk) toll (2200 + 248)).script (pair [] pk) 1)
      (dawn 2704 reserve) 0x400000 (executing f (nativeBoard tx.body i input pk
        (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)) := by
    refine entered native_dawning (native_guard (ctx := ⟨coins.map Coin.output, i, tx⟩) l r)
      (native_listed l r 1 (by decide)) _ parses (fun t mem => ⟨rfl, .inr (bare t mem)⟩)
      (by decide : 2448 + 256 ≤ 2704) (by decide) carried ?_ facts
    refine le_trans ?_ ground_room.ge
    have : pk.length * toll ≤ 42 * toll := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add_right this reserve).trans ?_
    decide
  refine (execute_native_accepts (S := pair [] pk) (pl := sceneAt 1 0x9000 pk.length)
    (base := 2 ^ 30) (F := toll) (need := 2200) (c := 30000) (w := dawn 2704 reserve)
    (Services.loop_services usable 0).guarded (Services.program_services usable 0).guarded
    Services.wire_services.guarded (Services.loop_services usable 0).guarded.sums rfl rfl ?_ more
    copy ordered selected spent left.symm right.symm things_bytes.symm rfl found active
    ⟨rfl, rfl⟩ (by decide) rich (native_program l r few found rfl rfl rfl) called).mono
    fun t done => ?_
  · refine fun version pl' script ecdsa vm small =>
      prices rfl rfl bounds (fun I m h => ?_) small le_rfl le_rfl
    have := h.inputs.spend.body
    rw [← vm] at this
    exact this.symm
  refine ⟨done.run.pc, done.run.stack, ?_⟩
  have := done.verdict
  cases eq : scriptCheck flags coins i tx <;> simp_all

end BtcLean.Impl.ISA.X86.Model
