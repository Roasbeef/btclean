import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.LoopWitnessHeld
import BtcLean.Impl.ISA.X86.KeyPathCall
import BtcLean.Impl.ISA.X86.KeyPathCarry

/-!
  # The engine before a key spend on x86-64

  After an output script with a version-one program of 32 bytes the engine
  names the program and the input, and the transaction holds the witness. The
  witness has the signature and at most an annex.

  Checked claims:
  * These facts survive all steps that keep the inputs and four words of the
    engine.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (WitnessHeld)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (KeySpend)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

/-- The engine at `vm` spends an output by the key path. The items of the witness are in the
order of the stack, so the last item of the witness is the first one here. -/
structure KeyGiven (p : Permissions) (lib : Library) (H : GoHeap) (e fee : Nat) (vm : Word)
    (ctx : SpendContext) (prog wit : Word) (key sig : List UInt8) (items : List Item)
    (room most : Nat) (I : Word → Prop) (m : Memory) :
    Prop where
  /-- The witness and the bytes of the program. -/
  input : WitnessHeld p vm ctx.index prog key wit items room I m
  /-- The fields of the engine for the program, with the version one. -/
  names : readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word key.length ∧
    readLE m (vm + 384) 8 = 1
  /-- The size of the program. -/
  size : key.length = 32
  /-- The witness is the signature, or the signature and an annex. -/
  shape : stripAnnex (items.map Item.bytes).reverse = [sig]
  /-- The arguments of the check of the signature. -/
  args : KeySpend p lib H e fee I m (passed m vm wit) (pushed m vm) ctx
    (items.map Item.bytes).reverse key sig most

variable {p : Permissions} {lib : Library} {H : GoHeap} {e fee : Nat} {vm prog wit : Word}
  {ctx : SpendContext} {key sig : List UInt8}
  {items : List Item} {room most : Nat} {I J : Word → Prop} {m heap : Memory}

/-- There are one or two items. -/
theorem KeyGiven.sizes (h : KeyGiven p lib H e fee vm ctx prog wit key sig items room most I m) :
    items.length = 1 ∨ items.length = 2 ∧ ∃ a, annex? (items.map Item.bytes).reverse = some a := by
  simpa using Loop.key_items h.shape

/-- The arguments of the check, after steps that keep the inputs and the fields for the
program. -/
theorem KeyGiven.moved (h : KeyGiven p lib H e fee vm ctx prog wit key sig items room most I m)
    (fixed : Span I vm 128) (same : ∀ x, I x → heap x = m x) (sub : ∀ x, I x → J x)
    (words : ∀ off, off = 392 ∨ off = 400 ∨ off = 408 →
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    KeySpend p lib H e fee J heap (passed heap vm wit) (pushed heap vm) ctx
      (items.map Item.bytes).reverse key sig most := by
  have low (off : Nat) (fits : off + 8 ≤ 128) :
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8 :=
    read_kept same (fixed.field off 8 fits)
  have some' : 1 ≤ items.length := by have := h.sizes; omega
  have row (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap (wit + word off) 8 = readLE m (wit + word off) 8 :=
    read_kept same ((h.input.witness.table.mono fun _ s => s.2).field off 8 (by omega))
  have row0 := row 0 (by decide)
  rw [show wit + word 0 = wit from BitVec.add_zero _] at row0
  refine h.args.kept same sub (fun k mem => ?_) fun k mem => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [words 392 (.inl rfl), words 408 (.inr (.inr rfl)), words 400 (.inr (.inl rfl)),
      row 8 (by decide), row0, row 16 (by decide), rfl, low 72 (by decide), low 96 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    exacts [low 104 (by decide), low 112 (by decide), low 88 (by decide)]

/-- All facts after steps that keep the inputs and the fields for the program. -/
theorem KeyGiven.kept (h : KeyGiven p lib H e fee vm ctx prog wit key sig items room most I m)
    (fixed : Span I vm 128) (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    KeyGiven p lib H e fee vm ctx prog wit key sig items room most J heap where
  input := h.input.steady same
  names := ⟨(words 392 (by decide)).trans h.names.1, (words 400 (by decide)).trans h.names.2.1,
    (words 384 (by decide)).trans h.names.2.2⟩
  size := h.size
  shape := h.shape
  args := h.moved fixed (fun x mem => (same x mem).2) (fun x mem => (same x mem).1)
    fun off one => words off (.inr one)

end BtcLean.Impl.ISA.X86.WitnessKeyPath
