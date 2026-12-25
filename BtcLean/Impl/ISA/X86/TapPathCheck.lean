import BtcLean.Impl.ISA.LoopWitnessInput
import BtcLean.Impl.ISA.X86.KeyPathCheck

/-!
  # The check of a Taproot witness as Step sees it on x86-64

  After an output script with a version-one program of 32 bytes Step calls
  verifyWitnessProgram. The key path and the script path do different work in
  this call, but Step uses only its verdict.

  Checked claims:
  * The facts about the call survive all steps that keep the inputs and four
    words of the engine.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (WitnessInput)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (KeyPassed Seat verify)

/-- The function has returned with the verdict `V`. It took at most `price` bytes from the heap,
and it changed only the word of the engine for the Taproot data. After a nil error the engine holds
a new object with these data. -/
def Decided (p : Permissions) (H : GoHeap) (vm : Word) (price : Nat) (V : Prop) (I : Word → Prop)
    (s t : State) : Prop :=
  Back s t ∧ GoEffect p writerAssert H (s.regs 4) ([(vm + 424#64, 8)] ++ [(s.regs 4 + 8, 32)])
    price s.mem t.mem ∧ (t.regs 0 = 0 ↔ V) ∧ (t.regs 0 = 0 → ∃ o, KeyPassed p H I s.mem vm o V t)

/-- A return after the check of a signature or of a commitment. -/
theorem Decided.passed {p : Permissions} {H : GoHeap} {vm o : Word} {price : Nat} {V : Prop}
    {I : Word → Prop} {s t : State} (back : Back s t)
    (effect : GoEffect p writerAssert H (s.regs 4) ([(vm + 424#64, 8)] ++ [(s.regs 4 + 8, 32)])
      price s.mem t.mem) (h : KeyPassed p H I s.mem vm o V t) : Decided p H vm price V I s t :=
  ⟨back, effect, h.verdict, fun _ => ⟨o, h⟩⟩

/-- Every later call of verifyWitnessProgram for the witness at `wit` returns with the verdict `V`
if the stack has `need` bytes and the heap has `low` and `price` bytes. -/
def Decides (p : Permissions) (lib : Library) (H : GoHeap) (vm wit : Word)
    (need count room low price : Nat) (V : Prop) (I : Word → Prop) (m : Memory) : Prop :=
  ∀ (J : Word → Prop) (d : Nat) (first : Memory) (s : State),
    (∀ x, I x → J x ∧ s.mem x = m x) →
    (∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE s.mem (vm + word off) 8 = readLE m (vm + word off) 8) →
    GoEnter p H d 40 verify btcdAMD64VerifyWitnessProgram J first s → need ≤ d →
    Seat p H ⟨s.regs 4, d, 40⟩ J vm s.mem →
    (s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word count ∧ s.regs 7 = word room) →
    low ≤ H.room s.mem → price ≤ H.room s.mem →
    Served p lib (Decided p H vm price V J s) s

/-- The engine at `vm` spends a Taproot output with the key `key`. The items of the witness are
in the order of the stack, so the last item of the witness is the first one here. The check of
the witness has the verdict `V`. -/
structure TapGiven (p : Permissions) (lib : Library) (H : GoHeap) (vm : Word) (i : Nat)
    (prog wit : Word) (key : List UInt8) (items : List Item) (need room low price : Nat)
    (V : Prop) (I : Word → Prop) (m : Memory) : Prop where
  /-- The witness and the bytes of the program. -/
  input : WitnessInput p vm i prog key wit items room I m
  /-- The fields of the engine for the program, with the version one. -/
  names : readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word key.length ∧
    readLE m (vm + 384) 8 = 1
  /-- The size of the program. -/
  size : key.length = 32
  /-- The verdict. -/
  decides : Decides p lib H vm wit need items.length room low price V I m

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm prog wit : Word} {key : List UInt8}
  {items : List Item} {i need count room low price : Nat} {V : Prop} {I J : Word → Prop}
  {m heap : Memory}

/-- The verdict stays after steps that keep the inputs and the fields for the program. -/
theorem Decides.kept (h : Decides p lib H vm wit need count room low price V I m)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    Decides p lib H vm wit need count room low price V J heap :=
  fun K d first s later fields => h K d first s
    (fun x mem => ⟨(later x (same x mem).1).1, (later x (same x mem).1).2.trans (same x mem).2⟩)
    fun off one => (fields off one).trans (words off one)

/-- All facts after such steps. -/
theorem TapGiven.kept
    (h : TapGiven p lib H vm i prog wit key items need room low price V I m)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    TapGiven p lib H vm i prog wit key items need room low price V J heap where
  input := h.input.steady same
  names := ⟨(words 392 (by decide)).trans h.names.1, (words 400 (by decide)).trans h.names.2.1,
    (words 384 (by decide)).trans h.names.2.2⟩
  size := h.size
  decides := h.decides.kept same words

end BtcLean.Impl.ISA.X86.WitnessTap
