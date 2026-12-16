import BtcLean.Impl.ISA.X86.EngineWitnessDispatchPayloads
import BtcLean.Impl.ISA.X86.ExecuteDispatchInvoke

/-!
  # The actual signature cache branch

  Checked claims:
  * The checker sees the cleared ECDSA tag through its own
    pushed link and supplies the same record to the next method.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- Entry stack pointer in the signature selector. -/
def selectorSP : Word := removalSP - 32

/-- Entry stack pointer of the ECDSA verification primitive. -/
def ecdsaSP : Word := selectorSP - 88

/-- The signature method tag comes from the earlier vector clear. -/
theorem DispatchCall.tag (call : DispatchCall y d) : readLE d.mem packetPtr 1 = 0 := by
  rw [call.mem]
  unfold dispatchMem dispatchFields dispatchSlice checkBlankMem checkTailMem checkHeadMem clearPair
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store]
  rw [Btcd.RiscV.readByte]
  rfl

/-- The nil-cache arm pushes the real +38 link and supplies the record. -/
structure SelectorAt (d e : State) : Prop where
  /-- Each instruction is checked. -/
  trace : CheckedTrace permissions d e
  /-- The helper runs at its mapped entry. -/
  pc : e.pc = btcdAMD64VerifySigCheckBase
  /-- AX is the old record address. -/
  packet : e.regs 0 = packetPtr
  /-- The saved caller words and zero register are determined. -/
  caller : e.regs 4 = selectorSP ∧ e.regs 5 = selectorSP + 24 ∧ e.regs 14 = 0x6000 ∧
    e.fsBase = d.fsBase ∧ e.regs 46 = 0 ∧ e.regs 47 = 0
  /-- The two actual stack stores are the only memory changes. -/
  mem : e.mem = storeLE 8 (storeLE 8 d.mem (selectorSP + 24) (d.regs 5)) selectorSP
    (btcdAMD64CheckSignatureBase + 38)

/-- The measured engine cache takes the nil branch to the selector. -/
theorem DispatchAt.route (h : DispatchAt j y d) : ∃ e, SelectorAt d e := by
  obtain ⟨mapped, ex, _⟩ := h.images.cache
  obtain ⟨top, _, thread, _, lo, hi⟩ := h.call.caller
  obtain ⟨_, e, path, pc, ptr, sp, mem, bp, g, seg, l, k⟩ :=
    dispatchRoute (sp := selectorSP) (r := d.regs) (f := d.flags) (fs := d.fsBase)
      mapped ex (writable (by decide) (by decide)) (by rw [thread]; exact readable (by decide))
      (by rw [thread, h.images.original.guard]; decide) top h.call.cache
  rw [← h.call.pc] at path
  exact ⟨e, path, pc, ptr.trans h.call.packet,
    ⟨sp, bp, g.trans thread, seg, l.trans lo, k.trans hi⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
