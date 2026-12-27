import BtcLean.Impl.ISA.RV64.GoRuntimeWitness
import BtcLean.Impl.ISA.RV64.ProgramEntry
import BtcLean.Impl.ISA.RV64.SpendLinked

/-!
  # The code of a P2WPKH spend in the concrete state on RV64

  Checked claims:
  * The concrete memory holds the code of the witness program and of the BIP143
    signature hash.
  * The library of simple functions meets the contracts of both.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyHash

set_option maxRecDepth 32768

variable {unlocking locking : List UInt8} {wit : Wit}

private theorem witness_sub : ∀ t ∈ OpCheckSig.witnessTexts, t ∈ Digest.codeParts ++ code := by
  simp only [OpCheckSig.witnessTexts, WitnessVerify.segwitTexts, HashDriver.texts,
    SegwitOutput.texts, List.cons_append, List.nil_append]
  pick_images

private theorem driver_sub : ∀ t ∈ HashDriver.constants, t ∈ Digest.constantParts ++ data :=
  fun _ mem => List.mem_append_left _ (List.mem_append_left _ mem)

/-- Each type descriptor of the hash lies in the memory. -/
theorem type_sub (k : GoType) : (k.base, k.image) ∈ Digest.constantParts ++ data := by
  cases k
  case digest => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
  all_goals simp only [GoType.base, GoType.image]; pick_image

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

private theorem wide {t : Word × Array (BitVec 8)} (at_ : t ∈ Digest.codeParts ++ code) :
    Linked access (fun x => access.readable x ∧ Input x) (mem unlocking locking wit) t :=
  have h := code_linked one two at_
  ⟨h.1, h.2.1.mono fun _ input => ⟨trivial, input⟩, h.2.2⟩

/-- The runtime and the code of payToPubKeyHashScript. -/
theorem pay_tools : PayTools access (Responds respond) arena.strict Input
    (mem unlocking locking wit) 0x1000 where
  code := code_linked one two (by pick_image)
  objectJump := code_linked one two (by pick_image)
  object := code_linked one two (by pick_image)
  growJump := code_linked one two (by pick_image)
  grow := code_linked one two (by pick_image)
  moveJump := code_linked one two (by pick_image)
  move := code_linked one two (by pick_image)
  bufferJump := code_linked one two (by pick_image)
  buffer := code_linked one two (by pick_image)
  copyJump := code_linked one two (by pick_image)
  copy := code_linked one two (by pick_image)
  header := data_held one two (by pick_image)
  byte := data_held one two (by pick_image)
  makes := responds ▸ Runtime.header usable
  grows := responds ▸ lengthens usable
  moves := responds ▸ Runtime.moves usable
  buffers := responds ▸ Runtime.buffers usable
  copies := responds ▸ Runtime.copies usable

/-- The runtime and the code of verifyWitnessProgram. -/
theorem verify_tools : VerifyTools access (Responds respond) arena.strict Input
    (mem unlocking locking wit) 0x1000 where
  code := code_linked one two (by pick_image)
  pay := pay_tools one two
  parser := code_linked one two (by pick_image)
  next := code_linked one two (by pick_image)
  set := code_linked one two (by pick_image)
  drop := code_linked one two (by pick_image)
  nip := code_linked one two (by pick_image)
  get := code_linked one two (by pick_image)
  makeJump := code_linked one two (by pick_image)
  make := code_linked one two (by pick_image)
  desc := data_held one two (by pick_image)
  barrier := ⟨Low.input (by decide), ⟨by decide, readable (by decide)⟩, barrier_off one two⟩
  tables := ⟨Low.input (by decide), Low.input (by decide), Low.input (by decide),
    tables_live one two, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  records := ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
    fun op => width_access op (off := 24) (k := 8) (by decide) (by decide) (by decide)⟩
  grows := responds ▸ Runtime.grows usable
  makes := responds ▸ Runtime.tables usable

/-- The runtime and the code of the segwit verifier. -/
theorem witness_tools : OpCheckSig.WitnessTools access (Responds respond) arena.strict silent
    (fun x => access.readable x ∧ Input x) 0x1000 32 (mem unlocking locking wit) where
  texts t at_ := wide one two (witness_sub t at_)
  types k := have h := data_held one two (type_sub k)
    ⟨h.1, h.2.1.mono fun _ input => ⟨trivial, input⟩, h.2.2⟩
  tables t at_ := have h := data_held one two (driver_sub t at_)
    ⟨h.1, h.2.1.mono fun _ input => ⟨trivial, input⟩, h.2.2⟩
  makes := responds ▸ Runtime.makes usable
  sha := responds ▸ (Runtime.sha usable (by decide) performs le_rfl).toShaCalls
  wire := responds ▸ ((linkage one two).wires usable performs (by decide) le_rfl).widen
    (fun _ input => ⟨trivial, input⟩) fun _ _ => rfl
  checks := responds ▸ SigCache.checks_nil (fun _ _ _ h => h) Runtime.verifies
  given := {
    code := wide one two (by pick_image)
    image := fun _ here => here.elim
    barrier := ⟨readable (by decide),
      (Low.input (by decide)).mono fun _ input => ⟨trivial, input⟩, barrier_off one two⟩ }
  steady := responds ▸ Runtime.steady usable performs

/-- The code that recognizes a witness program. -/
theorem builder : BuildWitness.NativeImage access Live (mem unlocking locking wit) old :=
  ⟨⟨code_live one two (by pick_image), code_live one two (by pick_image)⟩,
    code_live one two (by pick_image)⟩

end

/-- The heap has enough room for Execute. -/
theorem program_room : programCost arena.strict silent silent 64 32 ≤ 0x7f0000 := by
  decide +kernel

end BtcLean.Impl.ISA.RV64.Example
