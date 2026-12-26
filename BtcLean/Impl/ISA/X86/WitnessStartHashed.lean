import BtcLean.Impl.ISA.X86.WitnessStartParsed
import BtcLean.Impl.ISA.X86.WitnessStartPrices

/-!
  # A script hash program in verifyWitnessProgram on x86-64

  Checked claim: `hash_runs`: for a program of 32 bytes and at most 1001 witness items the
  function starts the script of the program, or it returns an error if there is none.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap : Word} {depth d fee e turn pay copy : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {v : Setup} {items : List Item}
  {program : List UInt8}

/-- The script hash program. -/
theorem hash_runs (T : Tools p lib H d fee e turn I start) (P : Prices H pay copy)
    (G : Given p I s.mem wit v program items) (few : items.length ≤ 1001)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (spilled vm wit cap link items.length) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (deep : 360 + d ≤ depth ∧ 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 102) sp g s)
    (regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
      s.regs 1 = word items.length)
    (size : program.length = 32) (rich : startCost H pay copy ≤ H.room first) :
    Served p lib (Returned p H sp g link depth I start vm main v program items
      (startCost H pay copy) first) s := by
  have most : startCost H pay copy = pay + (H.charge 96 + H.charge 24 + (copy + H.charge 24)) :=
    rfl
  have before := b.effect.grown.room
  have opened := hash_opens T P.message G b E F deep canonical run regs size (by omega)
  refine opened.bind fun t out => ?_
  change Served p lib _ t
  rcases out with no | ⟨x, rest, h⟩
  · exact .done (no.returned (by omega))
  obtain ⟨same, only⟩ := h.starts size
  obtain ⟨rfl, _, short, _, run, nil, b, G, E, F⟩ := h
  rw [List.length_cons] at few
  obtain ⟨span, stored, fits, limit⟩ := G.witness.bytes x (.head _)
  have copies := P.stack rest.length (by omega)
  have left := b.effect.grown.room
  refine (delivers (.inr rfl) T.image T.code T.calls T.error T.needs (front := [x])
    (rest := rest) (script := x.bytes) (room := x.cap) (K := fun _ => False)
    b E (by omega) canonical run nil G (by omega) F rfl rfl
    (by unfold listCost; omega) (input_apart b.kept E span).1 (input_clear F E span) stored
    (fun i lt => .inl (span.2 i lt).2) ⟨fits, limit, by omega⟩ nofun).mono
      fun y ⟨run, b, out⟩ => ⟨run, b.weaken ?_, delivered same only out⟩
  unfold listCost
  omega

end BtcLean.Impl.ISA.X86.WitnessStart
