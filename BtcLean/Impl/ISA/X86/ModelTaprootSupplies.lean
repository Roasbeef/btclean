import BtcLean.Impl.ISA.X86.CallsDeeper
import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.LoopProgramGuarded
import BtcLean.Impl.ISA.X86.LoopProgramLibrary
import BtcLean.Impl.ISA.X86.ModelNativeImage
import BtcLean.Impl.ISA.X86.ModelTaprootCaller
import BtcLean.Impl.ISA.X86.TapPathSupplies
import BtcLean.Impl.ISA.X86.TaprootGuarded
import BtcLean.Impl.ISA.X86.TaprootLibrary
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # The linked program and the library of the Taproot example on x86-64

  The theorems about a Taproot output have premises about the linked program,
  the runtime and the libraries. One memory and one library meet them for both
  paths, so the premises cannot contradict each other.

  Checked claims:
  - the memory and the library of the example meet the premises about Execute
    that both paths share;
  - they also meet the premises about the signature check.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.KeyFixture (record table)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Impl.ISA.X86.WitnessTap
open BtcLean.Script

set_option maxRecDepth 65536

variable {body : TxBody} {i most : Nat} {input : TxIn} {pk : List UInt8}
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word}

/-- What the library takes at most. One call uses at most two words of the stack. -/
def costs : Loop.Fees := ⟨16, 32, 0, 32, 0, 0, 32⟩

/-- The bound for the heap of one opcode with its error. -/
def dues : Nat := 2 ^ 30 + 128

/-- The arena rounds a size up to words. -/
theorem charge_le (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- All code of the example is in the memory. -/
theorem tap_texts (l : Fits body i input [] pk) (r : Room ledge items)
    {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
    Linked permissions Stored (minted body i input pk items outs amount) t :=
  (linked_root l mem).steady fun _ h => minted_rooted r h

/-- So are its constants. -/
theorem tap_constants (l : Fits body i input [] pk) (r : Room ledge items)
    {t : Word × Array (BitVec 8)} (mem : t ∈ data) :
    Constant permissions Stored (minted body i input pk items outs amount) t :=
  (constant_root l mem).steady fun _ h => minted_rooted r h

private theorem hash_sub : ∀ t ∈ texts, t ∈ code := by
  unfold texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [code, OpCheckSig.texts, HashDriver.texts, Wire.texts, Wire.lendTexts, Wire.tagTexts,
    engine, native, keySpend, here, List.mem_append, List.mem_cons, true_or, or_true, and_true]

private theorem constant_sub : ∀ t ∈ Taproot.constants, t ∈ data := by
  unfold Taproot.constants
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp [data, OpCheckSig.tables, HashDriver.constants, Wire.tagTables, keyConstants]

/-- The code and the library calls of verifyTaprootKeySpend. -/
theorem tap_tools (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 62)
    (large : 32 ≤ most) (price : arena.heap.charge most ≤ most) :
    BuildTools permissions (Services.loopLibrary arena) heap (costs.stack + 8) Stored
      (minted body i input pk items outs amount) costs.stack most most := by
  have runtime := (Services.loop_services (p := permissions) usable 16).guarded
  have buffer := (Services.buffer_services (depth := costs.stack) (most := most) (I := Stored)
    (start := minted body i input pk items outs amount) usable small price).guarded
  have scripts := (Services.script_services (depth := costs.stack) (most := most) usable
    small price).guarded
  have annex := (Services.annex_services (depth := costs.stack) (most := most) usable
    large).guarded
  have schnorr := (Services.schnorr_services (p := permissions) (A := arena)
    (depth := costs.stack) (most := most) (fee := most)).guarded
  have opcodes := ((loop_image_root l).steady fun _ h =>
    minted_rooted (outs := outs) (amount := amount) r h).signing.opcodes
  have signing := runtime.signing Stored (minted body i input pk items outs amount)
  have types (k : GoType) : (k.base, k.image) ∈ data := by
    cases k <;> simp [data, constants, descriptors, keyConstants, HashDriver.constants,
      OpCheckSig.tables, Wire.tagTables]
  exact {
    verify := {
      hash := {
        user := user
        texts := fun t mem => tap_texts l r (hash_sub t mem)
        constants := fun t mem => tap_constants l r (constant_sub t mem)
        types := fun k => tap_constants l r (types k)
        makes := signing.makes
        buffer := buffer
        sha := runtime.sums.deeper le_rfl large
        wire := (Services.wire_services (p := permissions) (A := arena) (depth := costs.stack)
          (fee := most)).guarded.runs
        writers := scripts.runs
        tagged := (Services.tag_services (most := most) usable large).guarded
        deep := by decide }
      texts := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
          simp [code, OpCheckSig.texts, HashDriver.texts, native, keySpend, annexed]
      table := tap_constants l r (by simp [data, keyConstants])
      annex := annex
      schnorr := schnorr
      quiet := ⟨opcodes.barrier, opcodes.off⟩ }
    parse := {
      user := user
      texts := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
          simp [code, OpCheckSig.texts, HashDriver.texts, native, keySpend]
      type := tap_constants l r (by simp [data, OpCheckSig.tables])
      schnorr := schnorr
      errors := Services.error_services signing.boxes }
    text := tap_texts l r (by simp [code, keySpend]) }

/-- The linked program and the library of the example meet the premises about Execute that both
paths share. -/
theorem tap_supplies (l : Fits body i input [] pk) (r : Room ledge items) :
    TapSupplies permissions (Services.loopLibrary arena) heap (seat 2720) costs Stored
      (minted body i input pk items outs amount) body (2 ^ 30) dues 2216 where
  image := (loop_image_root l).steady fun _ h => minted_rooted r h
  runtime := (Services.loop_services usable 16).guarded
  price j perms heapAt whole small deep rich :=
    prices_at 16 heapAt perms l.bounds whole small deep rich
  more n few := by
    have := charge_le n
    have := charge_le 24
    unfold dues
    omega
  deep := le_rfl
  between := (first_image_root l).steady fun _ h => minted_rooted r h
  code := tap_texts l r (by simp [code, native])

/-- NewEngine returns an engine with the output that the fetcher returned, and then Execute
returns with the verdict `ok`. All steps start from the first memory of the example. -/
def TapChecks (body : TxBody) (i : Nat) (input : TxIn) (pk : List UInt8)
    (items : List (List UInt8)) (outs : List TxOut) (amount : Word) (flags : Script.Flags)
    (f : Flags) (ok : Bool) : Prop :=
  ∃ vm pair main alt q s, ReturnedFetched permissions lasts respond old 0 vm pair main alt
      (keyRegisters flags i pk amount) f (minted body i input pk items outs amount) 0xc000 0
      (nativeWords (keyRegisters flags i pk amount) 1 32) (word body.inputs.val.length) 0x4000
      (record ledge) Services.fetchAt (record ledge) q s ∧
    Served permissions (Services.loopLibrary arena) (Judged old 0x400000 ok) (invoke s 0x400000)

end BtcLean.Impl.ISA.X86.Model
