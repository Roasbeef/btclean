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
  * The memory and the library of the example meet the premises about Execute
    that both paths share.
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
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word} {base : Nat}

/-- What a call takes at most. The linked writers for a buffer use up to 680 bytes of the stack,
and the library uses less. -/
def costs : Loop.Fees := ⟨680, 32, 0, 32, 0, 0, 32⟩

/-- The heap that one call takes at most if no message has more than `most` bytes. A linked
writer can make its buffer larger four times. -/
def fare (most : Nat) : Nat := 16 * most + 32804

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

/-- The linked program and the library of the example meet the premises about Execute that both
paths share. -/
theorem tap_supplies (l : Fits body i input [] pk) (r : Room ledge items)
    (large : 2 ^ 30 ≤ base) :
    TapSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (minted body i input pk items outs amount) body base (base + 128) 2880 where
  image := (loop_image_root l).steady fun _ h => minted_rooted r h
  runtime := (Services.loop_services usable costs.stack).guarded
  price j perms heapAt whole small deep rich :=
    prices_at costs.stack heapAt perms l.bounds whole small deep (large.trans rich)
  more n few := by
    have := charge_le n
    have := charge_le 24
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
