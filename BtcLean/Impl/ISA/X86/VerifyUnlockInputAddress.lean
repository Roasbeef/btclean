import BtcLean.Impl.ISA.X86.VerifyUnlockInputCursor

/-!
  # The current input address of the full vector

  The actual loop reads the saved method mask on every iteration.
  Each active index lies within the 104-byte input arena, including
  its two last scalar fields.

  Checked claims:
  * A clear mask selects the ordinary vector and its exact first address.
  * An active record lies wholly in readable memory above the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

variable {body : TxBody}

/-- The absolute address of the current transaction input. -/
def inputRecord (j : Nat) : Word := Core.Legacy.entry 0x2500000 104 j

/-- Every active record is wholly readable and lies above the hash frame. -/
theorem inputRange (limits : Spend.TxLimits body) (active : j < body.inputs.val.length) :
    UserSpan permissions.readable (inputRecord j) 104 ∧
    0x2500000 ≤ (inputRecord j).toNat ∧ (inputRecord j).toNat + 104 ≤ 0x2900000 := by
  have max := limits.inputs
  have atRecord : (inputRecord j).toNat = 0x2500000 + 104 * j := by
    simp only [inputRecord, Core.Legacy.entry, word, BitVec.toNat_add,
      show (0x2500000 : Word).toNat = 0x2500000 from rfl, BitVec.toNat_ofNat]
    omega
  exact ⟨readable (by omega), by omega, by omega⟩

/-- The retained ANYONECANPAY word makes the linked comparison choose
the full input vector. RAX reads the base of the original allocation. -/
theorem InputCursor.vector (h : InputCursor body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 324) :
    ∃ y, CheckedTrace permissions s y ∧ y.pc = coreAMD64SignatureHashBase + 640 ∧
      y.mem = s.mem ∧ y.regs 0 = 0x2500000 ∧ InputCursor body i coin hash signature j bytes y := by
  obtain ⟨sp, arg, index, script, ctx, fs, df⟩ := h.regs
  obtain ⟨_, _, _, _, mask, _⟩ := h.flags
  obtain ⟨_, y, path, pc, tls, mem, vec, rsp, txPtr, r14, bx, r13⟩ :=
    loopHead (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp arg mask
      (readable (by decide)) (readable (by decide))
  rw [← site] at path
  have trace : CheckedTrace permissions s y := path
  exact ⟨y, trace, pc, mem, vec.trans h.source.fields.2.inputStart,
    h.same mem ⟨rsp, txPtr, r14.trans index, bx.trans script, r13.trans ctx,
      tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
