import BtcLean.Impl.ISA.LoopList
import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.X86.LoopSpend

/-!
  # The fixed facts of a legacy spend in btcd's script loop on x86-64

  Three kinds of facts stay true during a whole run of Execute: the program is
  loaded, the engine holds the transaction, and the engine holds the scripts.

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SpendContext)

/-- The fixed facts about the memory of one spend with the scripts `S`. The mark
is 1 for a P2SH input. -/
structure SpendInputs (p : Permissions) (ctx : SpendContext) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) (mark : Word := 0) : Prop where
  /-- The program and its constants. -/
  image : LoopImage p I m
  /-- The transaction and the signed index. -/
  spend : SpendGiven p ctx pl.vm I m mark
  /-- The scripts of the engine. -/
  entry : ∀ i < pl.count, ScriptAt p I m pl.table i (S i).2.1 (S i).2.2 (S i).1

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem SpendInputs.steady {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {I J : Word → Prop} {m heap : Memory} {mark : Word} (h : SpendInputs p ctx pl S I m mark)
    (same : ∀ x, I x → J x ∧ heap x = m x) : SpendInputs p ctx pl S J heap mark where
  image := h.image.steady same
  spend := h.spend.steady same
  entry i lt := (h.entry i lt).kept same

/-- The run of a legacy spend `ctx` with the script flags `flags`. One opcode
may take `fee` bytes from the heap, and it needs `need` bytes of the stack. -/
def spendJob (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext) (pl : Place)
    (S : Scripts) (fee need : Nat) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra := SpendInputs p ctx pl S
  steady _ _ _ _ h same := h.steady same
  fee := fee
  need := need

end BtcLean.Impl.ISA.X86.Loop
