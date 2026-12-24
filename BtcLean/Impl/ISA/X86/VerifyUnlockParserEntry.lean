import BtcLean.Impl.ISA.X86.VerifyUnlockParserFrame

/-!
  # From the returned legacy digest to public key verification

  The dispatch uses the checker object still held in RBX. The direct
  callee saves the checker return state and retains the two copies
  and digest pointer through its own prologue.

  Checked claims:
  * At +393 the method comparison reaches the public key verifier.
  * Its frame contains the original register values, link and guard.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

/-- The live public key verifier has saved its caller and is about
to examine the first byte of the actual copied key. -/
structure AtVerifyTag (y a : State) : Prop where
  /-- The checked call and prologue share the exact verifier entry. -/
  path : ∃ entry, CheckedTrace permissions y entry ∧ entry.pc = coreAMD64PubKeyVerifyBase ∧
    CheckedTrace permissions entry a
  /-- The verifier reaches the block containing the tag load. -/
  pc : a.pc = coreAMD64PubKeyVerifyBase + 38
  /-- The verifier has reserved its locals and kept the key pointer. -/
  args : a.regs 4 = verifySP ∧ a.regs 7 = y.regs 15
  /-- The other live verifier fields come from the hash return. -/
  live : VerifyLive y a
  /-- The five saved words agree with the checker. -/
  saved : VerifySaved y a.mem
  /-- All writes stay strictly below the checker's frame. -/
  frame : Scan.Framed y.mem a.mem 0x27000 1024

/-- The installed checker reaches the tag test in the linked public
key verifier with its original operands and digest still in memory. -/
theorem LegacyHashReturn.verifyTag
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) : ∃ a, AtVerifyTag y a := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨pc, top, _, obj, _, _, _, _, _, tls, _⟩ := h.checker
  obtain ⟨vptr, _, slot, code⟩ := h.memory.source.checker size
  obtain ⟨_, e, called, site, thread, mem, stack, pub, digest, vec, bx, bp, r12, r13, r14, r15⟩ :=
    Eval.PubKey.dispatch (f := y.flags) (fs := y.fsBase) code
      (executable (by decide) (by decide +kernel)) top obj vptr slot
      (readable (by decide)) (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide))
  rw [← pc] at called
  have call : CheckedTrace permissions y e := called
  obtain ⟨image, access⟩ := (h.memory.source.parsers size).verify
  have seg := thread.trans tls
  have link : readLE e.mem (verifySP + 168) 8 = coreAMD64CheckECDSASignatureBase + 432 := by
    rw [mem]
    exact Scan.read_eight ..
  obtain ⟨_, a, path, next, fs, savesAt, rsp, sig, out, keyAt, u13, u14, u15⟩ :=
    Eval.PubKey.save (f := e.flags) (fs := e.fsBase) (sp := verifySP)
      (Eval.preserve call image access) access stack (writable (by decide) (by decide))
      (by rw [seg]; exact readable (by decide))
      (by rw [seg]; exact separate (by decide) (by decide) (by decide))
  rw [show coreAMD64PubKeyVerifyBase + 0 = coreAMD64PubKeyVerifyBase by decide, ← site] at path
  refine ⟨a, ⟨e, call, site, path⟩, next, ⟨rsp, keyAt.trans pub⟩,
    ⟨sig.trans vec, out.trans digest, u13.trans r13, u14.trans r14, u15.trans r15, fs.trans seg⟩,
    ?_, ?_⟩
  · rw [savesAt, seg]
    exact verifySaved link bx bp r12
  rw [savesAt]
  intro addr n gap
  rw [saves_frame _ verifySP _ _ addr n (gap.storeField 848 168 (by decide)), mem]
  exact (gap.storeField 1016 8 (by decide)).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
