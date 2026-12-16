import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerHistory

/-!
  # The x86-64 signer fills its original allocation

  Checked claims:
  * The checked caller loads the saved result address and copies the measured 32-byte digest.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The final copy is confined to the allocated 32-byte result. -/
theorem signerCopy_kept (m : Memory) :
    Core.Heap.Preserved live old 296 m (copyFields m (signingSP + 8) singlePtr 4) := by
  intro a k access _
  apply copyFields_span _ _ _ 4 4 (by decide) (by decide)
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ singlePtr.toNat := by decide
  have top : singlePtr.toNat + 32 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- The measured pointer from +232 identifies the original allocation.
The two checked stores read the complete result returned by the driver. -/
theorem DriverReturned.fill (state : DriverReturned v t)
    (source : LegacyHashAt m body i hash sig method j s u)
    (frame : SignerFrame u t) (allocation : SigningGrant scratch k g)
    (prev : permissions.Within p) :
    ∃ a, CheckedTrace p t a ∧ a.pc = btcdAMD64CalcSignatureHashBase + 697 ∧
      a.regs 4 = signingSP + 8 ∧ a.regs 14 = 0x6000 ∧ a.fsBase = t.fsBase ∧
      a.regs 46 = 0 ∧ a.regs 47 = 0 ∧ a.regs 0 = singlePtr ∧
      a.mem = copyFields t.mem (signingSP + 8) singlePtr 4 := by
  have img := source.code.after frame.kept
  have ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size :=
    img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩
  obtain ⟨top, _, gor, lo, hi⟩ := state.caller
  obtain ⟨_, r, start, pc, base, _, thread, fs, low, high, src, dst, mem⟩ :=
    wireSignerStart (p := p) (sp := signingSP) (r := t.regs) (f := t.flags)
      (fs := t.fsBase) img.1 ex top (cloneRead prev (by decide))
  rw [← state.pc] at start
  have write : UserSpan p.writable singlePtr 32 :=
    allocation.fresh.2.1.mono (fun a h => ⟨h.1, prev.2.2 a h.2⟩)
  obtain ⟨_, a, path, atA, stack, _, g', seg, l, h, _, ptr, out⟩ :=
    wireDigestSigner (p := p) (src := signingSP + 8) (r := r.regs) (f := r.flags) (fs := r.fsBase)
      (mem.symm ▸ img.1) ex (separate (by decide) (by decide) (by decide))
      (cloneRead prev (by decide)) write src (dst.trans state.result)
  rw [← pc] at path
  exact ⟨a, start.trans path, atA, stack.trans base, g'.trans (thread.trans gor),
    seg.trans fs, l.trans (low.trans lo), h.trans (high.trans hi), ptr, mem ▸ out⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
