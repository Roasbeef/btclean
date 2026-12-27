import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.LoopTaprootCases
import BtcLean.Impl.ISA.X86.EngineNestedCalled
import BtcLean.Impl.ISA.X86.EngineProgramGiven

/-!
  # The program of a P2SH input script on x86-64

  Checked claims:
  * If the input script is the push of a redeem script with a witness program, then
    this program starts at the fourth byte of the input script.
  * When Execute starts, the engine holds the address and the length of the program, and the
    witness.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Arrival ProgramGiven headless)
open BtcLean.Script

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room spare ver depth copy : Nat} {sig pk redeem program : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {wit c : Word} {items : List Item}
  {lib : Library}
  {o : Word × Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- The program lies inside the input script, after the size of the redeem script, the version
and the size of the program. -/
theorem EngineBase.nested_text
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
    (only : sig = pushEncoding redeem) (found : witnessProgram? redeem = some (ver, program)) :
    (Span (Seen p I) (at_.script + 3) program.length ∧
      ∀ j (lt : j < program.length), m (at_.script + 3 + word j) = program[j].toBitVec) ∧
      at_.script + 3 ≠ 0 ∧ program.length < 2 ^ 63 := by
  obtain ⟨-, shape, -⟩ := nested_shape found
  obtain ⟨op, inner, low, high⟩ := version_shape found
  have whole := only.trans (shape.trans (congrArg (_ :: ·) inner))
  have fits := h.scripts.1.1
  have size : sig.length = program.length + 3 := by
    rw [whole]
    simp only [List.length_cons]
  refine ⟨?_, fun zero => ?_, by omega⟩
  · have span : Span (Seen p I) at_.script sig.length := ⟨fits, fun j lt =>
      ⟨((h.unlocking.access.lookup j lt).2.2.1.2 j lt).2, h.scripts.1.2 j lt⟩⟩
    exact tail_text (front := [UInt8.ofNat redeem.length, op, UInt8.ofNat program.length]) whole
      span h.unlocking.contents
  · have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at this
    change (at_.script.toNat + 3) % 2 ^ 64 = 0 at this
    omega

/-- When Execute starts, the engine holds the program of the redeem script and the witness, and
the list of scripts can grow. -/
theorem EngineBase.nested_at {j : Job}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
    (w : WitnessArguments p I m r ctx wit items room)
    (long : 1000 < items.length → LongSupplies p lib H depth items.length copy)
    (small : ∀ script stack, Starts program (sent items) script stack → stack.length ≤ 1000)
    (ret : BuiltWith true p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s (some (nestedWords at_.script c 0 program.length)) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (only : sig = pushEncoding redeem) (found : witnessProgram? redeem = some (0, program))
    (at₀ : j.p = p ∧ j.H = H) (at₁ : j.pl.vm = vm ∧ j.pl.table = pair ∧ j.pl.count = 2)
    (extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m) :
    ProgramGiven j lib (opening a r vm pair J spare) ctx.index (at_.script + 3) program wit items
      room 2 depth copy (invoke s ra).mem := by
  obtain ⟨⟨text, read⟩, some'⟩ := h.nested_text only found
  exact h.program_given w long small ret arrival wide text read some' at₀ at₁ extra

end BtcLean.Impl.ISA.X86.NewEngine
