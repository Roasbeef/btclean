import BtcLean.Impl.ISA.X86.WitnessHashOperands
import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # A state on the way to the three BIP143 hashes

  The selection blocks keep the live registers. They change nothing but
  the three hash slots.

  Checked claims:
  * A block that keeps memory preserves the contents of the slots.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m heap : Memory} {G : Nat → Word} {off : Word}
  {t u : State} {a b c : List UInt8}

/-- The routine on the way to the constructor. -/
structure Seat (sp fs : Word) (m : Memory) (G : Nat → Word) (regs : List Nat)
    (a b c : List UInt8) (off : Word) (t : State) : Prop where
  /-- The program counter in SignatureHash. -/
  pc : t.pc = here + off
  /-- The live registers. -/
  live : ∀ j ∈ regs, t.regs j = G j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- Only the three slots have changed. -/
  mem : Changes (spots sp [hashes]) m t.mem
  /-- Their contents. -/
  slots : Slots t.mem sp a b c

/-- A checked block that keeps memory moves the seat. -/
theorem Seat.move {off' : Word} {rs qs : List Nat} (h : Seat sp fs m G rs a b c off t)
    (path : CheckedTrace p t u) (pc : u.pc = here + off') (tls : u.fsBase = t.fsBase)
    (sub : ∀ j ∈ qs, j ∈ rs) (regs : ∀ j ∈ qs, u.regs j = t.regs j) (mem : u.mem = t.mem) :
    Seat sp fs m G qs a b c off' u :=
  ⟨pc, fun j q => (regs j q).trans (h.live j (sub j q)), tls.trans h.tls,
    path.direction.trans h.direction, mem ▸ h.mem, mem ▸ h.slots⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
