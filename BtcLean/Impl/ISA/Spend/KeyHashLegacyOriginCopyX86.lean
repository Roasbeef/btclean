import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginX86

/-!
  # The signing caller through the x86-64 transaction copy

  Checked claims:
  * Both copy loops retain the measured original signing invocation.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- All four table and record choices lead from the same signing caller
to the copied transaction. -/
theorem XOutputThrough.linked {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → Prop}
    (path : XOutputThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b w y : X86.State},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b → CloneOutput tx.body i a b tx.body.outputs.val.length w →
      y.pc = btcdAMD64ShallowCopyTxBase + 807 →
      y.regs = w.regs → y.fsBase = w.fsBase → y.mem = w.mem →
      P (u.regs 0) a b y → Q (u.regs 0) a b y) :
    XOutputThrough tx i input hash signature key method verdict Q := by
  unfold XOutputThrough XInputThrough XCloneThrough at path ⊢
  apply XHashThrough.linked path
  rintro _ _ mode _ _ origin site ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, types, space, before⟩
  subst mode
  refine ⟨rfl, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, types, space, ?_⟩
  intro first second third fourth
  obtain ⟨c, d, e, f, g, z, w, u, x, launch, cursor, init, trace, full, out, frame, fields,
    copied, grants, q, j, last, setup, beginRows, rows, done, step, pc, regs, tls, same, pass⟩ :=
    before first second third fourth
  exact ⟨c, d, e, f, g, z, w, u, x, launch, cursor, init, trace, full, out, frame, fields,
    copied, grants, q, j, last, setup, beginRows, rows, done, step, pc, regs, tls, same,
    more origin site cut exit entry ask done pc regs tls same pass⟩

/-- Input and output edits retain the original site and the measured copy. -/
theorem XInputSliceThrough.linked {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputSliceThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z q : X86.State},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      TxFixture.BodyAt z.mem (RV64.EngineWitness.window 0 + 8) i tx.body →
      SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z q →
      P (u.regs 0) a b z q → Q (u.regs 0) a b z q) :
    XInputSliceThrough tx i input hash signature key method verdict Q := by
  unfold XInputSliceThrough XSequencesThrough XBlankedThrough XModeThrough XScriptsThrough
    XCursorThrough at path ⊢
  apply XOutputThrough.linked path
  rintro _ _ _ _ _ _ _ _ _ origin site cut exit entry start _ _ _ _ _
    ⟨z, w, ret, copy, body, run, init, space, j, x, walk, full, out, pc, regs, fs, mem,
      y, go, work, choice, permit, u, f, track, test, final, blank, ar, v, q, seq, stop,
      done, endPc, a, way, ready, pass⟩
  exact ⟨z, w, ret, copy, body, run, init, space, j, x, walk, full, out, pc, regs, fs, mem,
    y, go, work, choice, permit, u, f, track, test, final, blank, ar, v, q, seq, stop,
    done, endPc, a, way, ready, more origin site cut exit entry start copy body ready pass⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
