import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStored
import BtcLean.Impl.ISA.RV64.ExecuteSigningDriver

/-!
  # The RV64 signing caller at its double-hash driver

  Checked claims:
  * The four closure and result writes change only the caller's temporary.
  * The actual array reply reaches the linked driver with its closure in x10.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {y z w x : State}

/-- The three eight-byte writes lie in the temporary above the working header. -/
theorem signingClosure_frame :
    Framed m (signingClosure m signingSP singlePtr) (signingSP + 208) 32 := by
  intro x n gap
  erw [signingClosure, (gap.storeField 8 8 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store, (gap.storeField 24 8 (by decide)).read_store]

/-- The actual grant reaches the linked hash driver on the same stack. -/
structure SigningInvocation (b x : State) : Prop where
  /-- The checked steps start with the ordinary allocation reply. -/
  trace : CheckedTrace permissions b x
  /-- The call reaches the hash driver. -/
  pc : x.pc = btcdRV64DoubleHashRawBase
  /-- The actual call link names the signing continuation. -/
  link : x.regs 1 = btcdRV64CalcSignatureHashBase + 502
  /-- The caller stack and thread registers survive. -/
  caller : x.regs 2 = signingSP ∧ x.regs 27 = 0x6000
  /-- The argument points at the serialization callback. -/
  arg : x.regs 10 = signingSP + 208
  /-- These stores capture the transaction, method and result address. -/
  mem : x.mem = signingTag (signingClosure b.mem signingSP singlePtr) signingSP

/-- The ordinary reply's register and stack supply the four capture
stores and the direct call with link +502. -/
theorem SigningGrant.invoke (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w)
    (ask : SigningRequest w a) (grant : SigningGrant scratch a b) :
    ∃ x, SigningInvocation b x := by
  have img := entry.signing.after (copied.kept.kept.trans
    (ready.frame.kept.trans (grant.held ask).kept))
  have safe : DisjointRead signingSP 296 btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, link, sp, g, _⟩ := ask.call
  have pc := grant.caller.1.trans link
  obtain ⟨d, first, atTag, top, gor, mem⟩ :=
    signingCapture img.1 img.2.1 safe (writable (by decide) (by decide))
      (by decide) (grant.caller.2.1.trans sp)
  rw [← pc] at first
  rw [grant.ptr] at mem
  have spill : Framed b.mem d.mem (signingSP + 208) 32 := mem.symm ▸ signingClosure_frame
  obtain ⟨x, last, target, returnWord, stack, thread, arg, final⟩ :=
    signingDriver (spill.mapped (safe.storeField 208 32 (by decide)) img.1) img.2.1 safe
      (writable (by decide) (by decide)) (readable (by decide)) (by decide) top
  rw [← atTag] at last
  rw [mem] at final
  exact ⟨x, first.trans last, target, returnWord,
    ⟨stack, thread.trans (gor.trans (grant.caller.2.2.1.trans g))⟩, arg, final⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
