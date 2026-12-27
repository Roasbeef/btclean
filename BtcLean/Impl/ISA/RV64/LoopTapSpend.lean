import BtcLean.Impl.ISA.LoopTapProgram
import BtcLean.Impl.ISA.RV64.LoopTapExit

/-!
  # A spend by a tapscript in btcd's loop on RV64

  Checked claims:
  * The premises on the memory survive the run of the locking script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext witnessSerializedSize)
open BtcLean.Script.Taproot (annex?)

/-- The heap for a tapscript of the length `size` with the signature budget `weight`, and for the
steps around it. -/
def tapBudget (j : Job) (fee more copy size weight : Nat) (control : List UInt8) : Nat :=
  size * j.fee + j.reserve size weight + 3 * j.H.charge 24 + (3 * j.H.charge 24 +
    leafPrice j.H fee more control + (WitnessKeyHash.payCost j.H + (j.H.charge 96 +
      j.H.charge 24 + copy + j.H.charge 24)))

/-- The engine and the transaction hold a spend of the output key `key` by a tapscript. The
witness has the items for the script, the script, the control block and maybe an annex. The
set `I` has the inputs of verifyWitnessProgram. It leaves out the word at offset 432 of the
engine. The services accept lengths up to `most`. -/
structure TapSpend (j : Job) (lib : Library) (w : Turn) (spend : SpendContext) (I : Word → Prop)
    (i : Nat) (prog : Word) (key : List UInt8) (wit : Word) (items : List Item)
    (inputs : List (List UInt8)) (control script : List UInt8)
    (room cap below e fee most more copy : Nat) (m : Memory) : Prop where
  /-- The output key, the witness and the space for one more script. -/
  at_ : TapAt j w i prog key wit items room cap m
  /-- What verifyWitnessProgram needs. -/
  asked : ∀ heap, (∀ x, w.I x → heap x = m x) →
    (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) →
    TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (384 + (w.a.depth - 640)) below e fee most more
      (items.map Item.bytes).reverse inputs key control script
  /-- Its inputs are inputs of the loop. -/
  sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x
  /-- The stack bound of the goroutine is not in the engine. -/
  guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat
  /-- The control block commits to a tapscript that btcd runs. -/
  early : earlyVerdict key control script = none
  /-- The script parses. -/
  parsed : Spend.Parses script
  /-- The transaction for the signature hash. -/
  base : ∀ I m, j.extra I m → LeafBase j.p I m j.pl.vm spend most
  /-- Address zero cannot be read. -/
  null : ¬j.p.readable 0
  /-- The services accept the annex. -/
  short : ∀ a, annex? (items.map Item.bytes).reverse = some a →
    (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- The budget is a positive 32-bit number. -/
  weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31
  /-- The heap. -/
  rich : tapBudget j fee more copy script.length
    (witnessSerializedSize (items.map Item.bytes).reverse + 50) control ≤ w.spare

variable {j : Job} {lib : Library} {w w' : Turn} {spend : SpendContext} {I : Word → Prop}
  {prog wit : Word} {key control script : List UInt8} {items : List Item}
  {inputs : List (List UInt8)} {m heap : Memory}
  {i room cap below e fee most more copy need cost : Nat}

/-- The premises survive the run of a script. -/
theorem TapSpend.went
    (T : TapSpend j lib w spend I i prog key wit items inputs control script room cap below e fee
      most more copy m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    TapSpend j lib w' spend I i prog key wit items inputs control script room cap below e fee
      most more copy heap := by
  have kept := (h.stretch (loop_stretch went.spent)).1
  have fields := went.rest h.toPrimed (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _)))
  have more_ : ∀ x, w.I x → w'.I x := fun x mem => (went.inputs x).mpr (.inl mem)
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  exact { T with
    at_ := T.at_.went h.toPrimed went
    asked := fun out one two => by
      rw [sameA, sameG]
      exact T.asked out (fun x mem => (one x (more_ x mem)).trans (kept x mem))
        fun x mem => (two x mem).trans (fields x mem)
    sub := fun x mem => ⟨more_ x (T.sub x mem).1, (T.sub x mem).2⟩
    guard := by rw [sameG]; exact T.guard
    rich := by rw [sameS]; exact T.rich }

end BtcLean.Impl.ISA.RV64.Loop
