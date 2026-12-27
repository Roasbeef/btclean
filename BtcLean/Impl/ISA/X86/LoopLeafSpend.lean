import BtcLean.Impl.ISA.LoopTapProgram
import BtcLean.Impl.ISA.X86.LoopLeafExit

/-!
  # A spend by a tapscript in btcd's loop on x86-64

  Checked claims:
  * The premises on the memory survive the run of the output script and stores to the stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTree (TreeGiven)
open BtcLean.Impl.ISA.X86.WitnessTurn (Crowded)
open BtcLean.Script (SpendContext witnessSerializedSize)
open BtcLean.Script.Taproot (annex?)

/-- The engine and the transaction hold a spend of the output key `key` by a tapscript. The
witness has the inputs of the script, the script, the control block and maybe an annex. The
hash services accept lengths up to `most`, and the runtime calls get `f` bytes of the stack. -/
structure LeafSpend (j : Job) (lib : Library) (w : Turn) (spend : SpendContext) (i : Nat)
    (prog wit : Word) (key control script : List UInt8) (inputs : List (List UInt8))
    (items : List Item) (room fee most more f : Nat) (m : Memory) : Prop where
  /-- The output key and the witness. -/
  tree : TreeGiven j.p j.pl.vm i prog wit key control script inputs items room most w.I m
  /-- The transaction for the signature hash. -/
  base : ∀ I m, j.extra I m →
    TapBase j.p I m j.pl.vm spend (annex? (items.map Item.bytes).reverse) most
  /-- The control block commits to a tapscript that btcd runs. -/
  early : earlyVerdict key control script = none
  /-- The script parses. -/
  parsed : Spend.Parses script
  /-- The budget is a positive 32-bit number. -/
  weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31
  /-- The list of scripts has no room for a third one. -/
  space : Spare j w 2 m
  /-- The heap. -/
  rich : leafBudget j fee more control inputs.length script.length
    (witnessSerializedSize (items.map Item.bytes).reverse + 50) ≤ w.spare
  /-- What the loop needs if the inputs may not fit in the table of the main stack. -/
  crowd : 1000 < inputs.length → Crowded j lib w i prog wit key control script inputs items room
    most f fee more m

variable {j : Job} {lib : Library} {w w' : Turn} {spend : SpendContext} {prog wit : Word}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item}
  {m heap : Memory} {i room fee most more need cost f : Nat}

/-- The premises survive the run of a script. -/
theorem LeafSpend.went
    (T : LeafSpend j lib w spend i prog wit key control script inputs items room fee most more f m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    LeafSpend j lib w' spend i prog wit key control script inputs items room fee most more f
      heap := by
  have at_ : TapAt j w i prog key wit items room 2 m :=
    ⟨T.tree.input, ⟨T.tree.names.1, T.tree.names.2.2⟩, T.space⟩
  exact { T with
    tree := T.tree.kept (fun x mem =>
        ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩)
      fun off one => went.rest_read h.toPrimed (o := 384) (k := 48) off 8
        (by simp [restWords, word]) (by omega)
    space := (at_.went h.toPrimed went).free
    rich := by rw [went.same.2.2]; exact T.rich
    crowd := fun many => (T.crowd many).went h went }

/-- They survive stores to the stack area. -/
theorem LeafSpend.off
    (T : LeafSpend j lib w spend i prog wit key control script inputs items room fee most more f m)
    (two : j.pl.count = 2) (h : Ready (j.under need) w m)
    (away : ∀ x, w.a.Off x → heap x = m x) :
    LeafSpend j lib w spend i prog wit key control script inputs items room fee most more f
      heap := by
  have at_ : TapAt j w i prog key wit items room 2 m :=
    ⟨T.tree.input, ⟨T.tree.names.1, T.tree.names.2.2⟩, T.space⟩
  refine { T with
    tree := T.tree.kept (fun x mem => ⟨mem, away x (h.frame.off x mem)⟩) fun off one => ?_
    space := (at_.off two h.toPrimed away).free
    crowd := fun many => (T.crowd many).off h away }
  have span : Span w.a.Off (j.pl.vm + word off) 8 :=
    (h.holds.engine_off h.frame).field off 8 (by omega)
  exact Taproot.read_kept away span

end BtcLean.Impl.ISA.X86.Loop
