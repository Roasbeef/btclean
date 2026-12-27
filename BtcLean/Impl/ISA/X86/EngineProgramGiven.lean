import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.LoopProgramGiven

/-!
  # The witness that NewEngine leaves for the loop, with any number of items on x86-64

  NewEngine makes a table of 1,003 rows for the main stack. A witness with more items does not fit
  in this table, so verifyWitnessProgram takes a longer one from the runtime.

  Checked claims:
  * When Execute starts, the engine holds the program and a witness with any number of items.
  * A witness with at most 1,000 items needs no more than this.
  * A longer witness needs the runtime calls that move the table, and the heap for the new one.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)
open BtcLean.Script

/-- What the runtime provides for a witness of `count` items, if they may not fit in the table of
the main stack. Its calls get `depth` bytes of the stack, and `copy` bounds the heap for the
items. -/
structure LongWitness (p : Permissions) (lib : Library) (H : GoHeap) (depth count copy : Nat) :
    Prop where
  /-- The runtime can move the table of the stack. -/
  grows : GrowsRows p lib H depth
  /-- The heap for the longer table and for the copy of the stack. The first opcode of the script
  can move the table once more. -/
  price : ∃ rate, RowPrice H rate ∧ 3 * (count - 1) * rate + H.charge (24 * (count - 1)) +
    (4 * (count - 1) + 2007) * rate ≤ copy

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room depth copy : Nat} {sig pk program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {hash : Bool} {wit prog cap : Word} {lib : Library}
  {items : List Item} {o : Word × Word} {x : Word} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- When Execute starts, the engine holds a version-zero program and its witness, and the loop has
what it needs for a long witness. -/
theorem EngineBase.program_given {j : Job} {spare : Nat}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (w : WitnessArguments p I m r ctx wit items room)
    (long : 1000 < items.length → LongWitness p lib H depth items.length copy)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s (some ⟨0, prog, word program.length, cap⟩) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) (at₀ : j.p = p ∧ j.H = H)
    (at₁ : j.pl.vm = vm ∧ j.pl.table = pair ∧ j.pl.count = 2)
    (extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m) :
    ProgramGiven j lib (opening a r vm pair J spare) ctx.index prog program wit items room 2
      depth copy (invoke s ra).mem where
  held := h.program_at w ret arrival wide text read some' at₀.1 at₁
  deep many := by
    obtain ⟨grows, price⟩ := long many
    obtain ⟨rfl, rfl⟩ := at₀
    obtain ⟨rfl, table, two⟩ := at₁
    have top : s.regs 4 = old + 208 := by
      rw [ret.top, h.top]
      bv_omega
    have cover := headless_covers arrival ret.separate wide
    exact {
      extra := extra
      guard := guard_headless arrival
      records := by
        rw [table, two]
        exact ⟨arrival.list.read.1, fun j lt => ⟨arrival.list.read.2 j lt,
          cover.list _ (hits_offset (a := pair) (n := 48) lt)⟩⟩
      input := (h.witness_input_in w ret arrival cover text read some').steady fun x mem =>
        ⟨mem, h.call_off arrival top x (arrival.taking.off x mem.1)⟩
      grows := grows
      price := price }

end BtcLean.Impl.ISA.X86.NewEngine
