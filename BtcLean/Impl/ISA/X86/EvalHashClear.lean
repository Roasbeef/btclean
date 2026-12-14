import BtcLean.Impl.ISA.X86.EvalHashReady
import BtcLean.Impl.ISA.X86.RepStosq

/-!
  # Calling the x86-64 SHA-256 constructor

  RDI and RCX come from the OP_HASH160 branch. The linked REP
  STOSQ clears thirteen words before the handler reloads the
  address of the context and pushes its caller link.

  Checked claims:
  * The checked stores and CALL enter the SHA constructor with
    the copied key slot and caller frame registers intact.
  * The only stores affect 104 context bytes and the pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

private def callPiece := isa_region coreAMD64EvalScript 9537 18

/-- This region includes the context clear and the constructor CALL. -/
def callCode := callPiece.val

/-- The linked interpreter supplies the bytes at EvalScript+9537. -/
theorem callCode_eq : callCode = region coreAMD64EvalScript 9537 18 := callPiece.property

/-- The SHA context starts at offset 1488. -/
def zeroed (m : Memory) (sp : Word) := repeatWord m (sp + 1488#64) 13 0

/-- The forward repeated store clears the context before the linked
CALL passes its address in RDI and saves it in RBX. -/
theorem invoke (mapped : Mapped base callCode m)
    (exec : UserSpan p.executable base callCode.size)
    (rsp : r 4 = sp) (rbp : r 5 = sp + 1840)
    (dest : r 7 = sp + 1488#64) (count : r 1 = 13) (val : r 0 = 0)
    (df : (r dfSlot).getLsbD 0 = false)
    (ctx : UserSpan p.writable (sp + 1488#64) 104)
    (write : UserSpan p.writable (sp - 8) 8)
    (user : (base + 130655).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 130655 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 7 = sp + 1488#64 ∧ t.regs 3 = sp + 1488#64 ∧
      t.regs 1 = 0 ∧ t.directionFlag = false ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.mem = storeLE 8 (zeroed m sp) (sp - 8) (base + 18)) := by
  x86_block mapped
  have flag : (⟨base, r, f, m, fs⟩ : State).directionFlag = false := df
  simp only [dest, count, val, ite_eq_left (And.intro flag
    (show (sp + 1488#64).toNat + 8 * (13 : Word).toNat ≤ 2 ^ 64 from ctx.1))]
  refine ⟨ctx, ?_⟩
  have next : Mapped base callCode (zeroed m sp) := by
    have apart := Payload.textAway ctx exec
    intro i hi
    exact (repeatWord_outside (apart _ hi)).trans (mapped _ hi)
  x86_block next
  simp only [rbp, rsp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨write, user, _, .refl, rfl, rfl, rfl, rbp, rfl, rfl, rfl, df, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
