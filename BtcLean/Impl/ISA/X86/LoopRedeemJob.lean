import BtcLean.Impl.ISA.X86.LoopSpendJob
import BtcLean.Impl.ISA.X86.PayToHashImage

/-!
  # The fixed facts of a P2SH spend in btcd's script loop on x86-64

  A P2SH spend needs more code than a spend without P2SH: the functions that
  copy a stack and restore it, and the parser for the redeem script. The engine
  also has a mark that this is a P2SH input.

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SpendContext)

/-- The image of the P2SH case of Step depends only on the inputs. -/
theorem PayToHash.Image.steady {p : Permissions} {I J : Word → Prop} {m heap : Memory}
    (h : PayToHash.Image p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    PayToHash.Image p J heap where
  user := h.user
  code t mem := (h.code t mem).steady same
  data t mem := (h.data t mem).steady same
  opcodes := h.opcodes.steady same
  named := by
    have row := h.opcodes.records.field (32 * 136) 32 (by decide)
    have at8 := read_steady (row.field 8 8 (by decide)) same
    have at16 := read_steady (row.field 16 8 (by decide)) same
    exact ⟨at8.trans h.named.1, at16.trans h.named.2⟩

namespace Loop

/-- The fixed facts about the memory of one P2SH spend with the input script and
the output script in `S`. The engine holds the signature cache `sc`, which `C`
allows. -/
structure RedeemInputs (p : Permissions) (ctx : SpendContext) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Prop where
  /-- The program, the transaction and the scripts. -/
  inputs : SpendInputs p ctx pl S I m 1 sc C
  /-- The code and the constants for the P2SH case of Step. -/
  image : PayToHash.Image p I m

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem RedeemInputs.steady {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {I J : Word → Prop} {m heap : Memory} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (h : RedeemInputs p ctx pl S I m sc C)
    (same : ∀ x, I x → J x ∧ heap x = m x) : RedeemInputs p ctx pl S J heap sc C where
  inputs := h.inputs.steady same
  image := h.image.steady same

/-- The run of a P2SH spend `ctx` with the script flags `flags`. One opcode may
take `fee` bytes from the heap, and it needs `need` bytes of the stack. The engine
holds the signature cache `sc`, which `C` allows. -/
def redeemJob (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (fee need : Nat) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra I m := RedeemInputs p ctx pl S I m sc C
  steady _ _ _ _ h same := h.steady same
  fee := fee
  need := need

end Loop

end BtcLean.Impl.ISA.X86
