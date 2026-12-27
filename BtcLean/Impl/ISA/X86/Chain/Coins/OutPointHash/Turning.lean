import BtcLean.Crypto.SipHash
import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The rounds of SipHash in registers on x86-64

The function keeps the state in four registers and never writes to memory after its first
instructions. The tactic `x_mix` compares the value of a register with the specification
of a round, and `hash_turn` does it for all registers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Known StateIn)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The function is at the offset `o` between two rounds. The state is in the registers
`at_`, and `more` lists other values. -/
def Turning (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (o : Word)
    (at_ : List Nat) (s : SipHash.State) (more : List (Nat × Word)) : State → Prop :=
  Reached (coreAMD64OutPointHashBase + o) fs fun u heap => u 4 = r 4 - 24#64 ∧
    Keeps saved u r ∧ Forward u ∧ StateIn at_ s u ∧ Known u more ∧
    Linked p CoreCoinsAMD64.image heap ∧ Changes [(r 4 - 24#64, 24)] m heap ∧
    readLE heap (r 4 - 16#64) 8 = readLE heap (fs + 40#64) 8

/-- The value of a register after a round. -/
macro "x_mix" : tactic => `(tactic|
  (x_fact
   try simp only [SipHash.State.round, SipHash.State.before, SipHash.State.behind,
     SipHash.State.close, BitVec.add_assoc, BitVec.xor_assoc, BitVec.add_comm,
     RV64.Chain.add_swap, BitVec.xor_comm, RV64.Chain.xor_swap]))

open Lean Parser.Tactic in
set_option hygiene false in
/-- Run the code from one cut between two rounds to the next, and compare the registers with the
specification. The pattern names the other known registers. The hypotheses are `host`, `site` and
`now`. -/
macro "hash_turn " stop:num " with " pat:rcasesPat : tactic => `(tactic|
  (obtain ⟨_, u, g, heap, seg⟩ := t
   obtain ⟨at_, tls, u4, kept, df, ⟨v0, v1, v2, v3⟩, more, code, changes, sg⟩ := now
   obtain $pat:rcasesPat := more
   dsimp only at *
   subst at_
   obtain rfl := tls.symm
   have ⟨link, _, stack, top, shown, bytes, vout, apart⟩ := site
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have code' := code .outPointHash
   x_run code' $stop
   refine reached ⟨by x_fact, by x_fact, by x_fact, ?_, ?_, code, changes, by x_fact⟩
   all_goals simp only [StateIn, Known]
   all_goals repeat' apply And.intro
   all_goals first | exact True.intro | x_mix))

end BtcLean.Impl.ISA.X86.Chain
