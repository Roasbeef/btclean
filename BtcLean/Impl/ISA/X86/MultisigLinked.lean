import BtcLean.Impl.ISA.X86.MultisigImage
import BtcLean.Impl.ISA.X86.MultisigNeeds
import BtcLean.Impl.ISA.X86.OpCheckSigLinked

/-!
  # The callees of btcd's x86-64 opcodeCheckMultiSig

  Checked claims:
  * The contracts of the calls of opcodeCheckSig and the linked code give all
    that opcodeCheckMultiSig needs below its frame.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {start : Memory} {depth d fee shaFee checkFee askFee : Nat}

/-- The image links the code of the ECDSA check, and the runtime checks
signatures with `d` bytes of stack and at most `checkFee` from the heap. -/
theorem ecdsa_linked (calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) : Ecdsa.Needs p lib H d checkFee I start where
  user := image.user
  dispatch := image.code _ (by simp [OpCheckSig.texts])
  check := image.code _ (by simp [OpCheckSig.texts])
  verify := image.code _ (by simp [OpCheckSig.texts])
  verifies := calls.verifies

/-- What the opcode needs below its frame. CheckSignature meets its contract for
the signature caches that the calls allow. -/
theorem needs_linked (calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) (deep : 944 + d ≤ depth) :
    Needs p lib H depth fee (DoubleHash.cost H shaFee) checkFee I start C where
  code := image.opcode _ (by simp [texts])
  pop := image.opcode _ (by simp [texts])
  nip := image.code _ (by simp [OpCheckSig.texts])
  number := image.opcode _ (by simp [texts])
  room := by omega
  make := image.lenders _ (by simp [Wire.lendTexts])
  slices := ⟨d, by omega, calls.slices⟩
  rows := fun k mem => image.descriptors _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [tables])
  create := image.driver _ (by simp [HashDriver.texts])
  makes := ⟨d, by omega, calls.makes⟩
  types := fun k mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact image.descriptors _ (by simp [tables])
    exact image.data _ (by simp [OpCheckSig.tables])
  checks := ⟨d, by omega, {
    user := image.user
    signature := image.code _ (by simp [OpCheckSig.texts])
    key := image.code _ (by simp [OpCheckSig.texts])
    convert := image.code _ (by simp [OpCheckSig.texts])
    type := image.data _ (by simp [OpCheckSig.tables])
    boxes := calls.boxes }⟩
  keyCode := image.code _ (by simp [OpCheckSig.texts])
  sigCode := image.code _ (by simp [OpCheckSig.texts])
  keys := ⟨d, by omega, calls.keys⟩
  signatures := ⟨d, by omega, calls.signatures⟩
  remove := ⟨16 + d, by omega, {
    code := image.code _ (by simp [OpCheckSig.texts])
    build := image.code _ (by simp [OpCheckSig.texts])
    delete := {
      user := image.user
      code := image.code _ (by simp [OpCheckSig.texts])
      next := image.code _ (by simp [OpCheckSig.texts])
      move := image.code _ (by simp [OpCheckSig.texts])
      make := image.lenders _ (by simp [Wire.lendTexts])
      equal := image.code _ (by simp [OpCheckSig.texts])
      body := image.code _ (by simp [OpCheckSig.texts])
      type := image.data _ (by simp [OpCheckSig.tables])
      copies := calls.copies
      compares := calls.compares
      slices := ⟨d, by omega, calls.slices⟩
      deep := by omega } }⟩
  digest := ⟨696 + d, by omega, calls.legacy image.toImage⟩
  check := ⟨d, by omega, ecdsa_linked calls image⟩
  cacheCheck := ⟨120 + d, by omega, calls.checks (ecdsa_linked calls image)⟩

end BtcLean.Impl.ISA.X86.Multisig
