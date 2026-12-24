import BtcLean.Impl.ISA.X86.VerifyUnlockParserEntry

/-!
  # Reaching the public key primitive on x86-64

  A recognized key shape lets the verifier recover the copy length
  directly from the tag at its first argument. No parser result is
  needed to reach this entry.

  Checked claims:
  * The checked trace reaches the exact public-key parse request.
  * The input is the entire original second push, the output is in
    the verifier frame and the linked context is readable.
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

/-- At the public key primitive the first parser request, all five
saved words and the unmodified higher caller are available. -/
structure AtPublicParser (key : List UInt8) (y k : State) : Prop where
  /-- The checked caller enters and executes the public key verifier. -/
  path : ∃ entry, CheckedTrace permissions y entry ∧ entry.pc = coreAMD64PubKeyVerifyBase ∧
    CheckedTrace permissions entry k
  /-- The exact public key call has all required resources. -/
  request : PublicRequest key k
  /-- R12 retains the public key object address. -/
  object : k.regs 12 = verifySP
  /-- The original key length fits the checker copy. -/
  bound : key.length ≤ 65
  /-- The verifier retains the local signature, digest and script registers. -/
  live : VerifyLive y k
  /-- The checker words survive the nested call. -/
  saved : VerifySaved y k.mem
  /-- The checker's frame and all other external reads remain unchanged. -/
  frame : Scan.Framed y.mem k.mem 0x27000 1024

private theorem tagOfCopy {pub : Word} (shape : Spend.HasKeyShape key)
    (stored : ∀ j, ∀ hj : j < key.length, m (pub + word j) = key[j].toBitVec) :
    ∃ tag, m pub = tag.toBitVec ∧ 0 < Spend.keySize tag ∧
      Spend.keySize tag = key.length ∧ key.length ≤ 65 := by
  cases key with
  | nil => contradiction
  | cons tag rest =>
    rw [Spend.HasKeyShape] at shape
    refine ⟨tag, ?_, by rw [← shape]; simp, shape.symm, ?_⟩
    · have first := stored 0 (by simp)
      rw [show pub + word 0 = pub by simp [word]] at first
      exact first
    rw [shape]
    unfold Spend.keySize
    split_ifs <;> decide

/-- The installed verifier calls the linked SEC1 routine with exactly
the second push, including both compressed and full-size keys. -/
theorem LegacyHashReturn.publicParser
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key) :
    ∃ k, AtPublicParser key y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨a, start⟩ := h.verifyTag size
  obtain ⟨entry, outer, entryPC, beginPath⟩ := start.path
  obtain ⟨_, _, _, _, _, _, _, _, pub, _, clear⟩ := h.checker
  have first := start.args.2.trans pub
  have copy : DisjointRead 0x27000 1024 (y.regs 15) 65 := by
    rw [pub]
    exact separate (by decide) (by decide) (by decide)
  obtain ⟨tag, byte, valid, length, bound⟩ := tagOfCopy shape h.keyBytes
  have data : a.mem (a.regs 7) = tag.toBitVec := by
    rw [start.args.2, ← byte]
    simpa [word] using start.frame.byte copy (by decide : 0 < 65)
  have images := (h.memory.source.afterVerifier start.frame).parsers size
  obtain ⟨_, b, measured, pc, tls, mem, count, sp', bx, bp, keyAt, u13, u14, u15⟩ :=
    Eval.PubKey.measure (f := a.flags) (fs := a.fsBase) images.verify.1 images.verify.2
      tag data (by rw [first]; exact readable (by decide)) valid
  rw [← start.pc] at measured
  have trace : CheckedTrace permissions a b := measured
  have stack := sp'.trans start.args.1
  obtain ⟨_, k, called, target, thread, written, top, ctx, out, inputAt, len, vec, digest,
      store, r13, r14, r15⟩ :=
    callParser (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve trace images.verify.1 images.verify.2) images.verify.2
      (by rw [mem]; exact images.slot.1) images.slot.2
      (by rw [stack]; exact writable (by decide) (by decide))
  rw [← pc] at called
  have path := beginPath.trans (trace.trans called)
  have result := out.trans stack
  have args := inputAt.trans (keyAt.trans first)
  rw [stack] at written top
  have inner : Scan.Framed a.mem k.mem 0x27000 984 := by
    rw [written, mem]
    exact fun _ _ gap => (gap.storeField 840 8 (by decide)).read_store _ _
  have frame : Scan.Framed y.mem k.mem 0x27000 1024 := fun _ _ gap =>
    (inner _ _ (fun j hj => (by decide : 984 ≤ 1024).trans (gap j hj))).trans (start.frame _ _ gap)
  have loaded := (h.memory.source.afterVerifier frame).parsers size
  obtain ⟨vecAt, digestAt, h13, h14, h15, seg⟩ := start.live
  refine ⟨k, ⟨entry, outer, entryPC, path⟩, ⟨?_, top, result, args, ?_⟩, store.trans stack, bound,
    ⟨vec.trans (bx.trans vecAt), digest.trans (bp.trans digestAt),
      r13.trans (u13.trans h13), r14.trans (u14.trans h14), r15.trans (u15.trans h15),
      thread.trans (tls.trans seg)⟩, start.saved.after inner, frame⟩
  · refine ⟨target, loaded.pub, ⟨ctx, loaded.context⟩, ⟨?_, by rw [top]; decide⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (CheckedTrace.direction (outer.trans path)).trans clear
    · rw [top, written]
      exact ⟨Scan.read_eight .., readable (by decide), by decide⟩
    · rw [top]
      exact ⟨by decide, writable (by decide) (by decide)⟩
    · rw [result]
      exact writable (by decide) (by decide)
    · refine ⟨?_, ?_⟩
      · rw [args]
        exact readable (by
          have eq : (checkerSP + 80).toNat = 160848 := rfl
          omega)
      intro j hj
      rw [inputAt, keyAt, start.args.2, frame.byte copy (hj.trans_le bound), h.keyBytes j hj]
    rw [args, result, top]
    have full : DisjointRead verifySP 64 (checkerSP + 80) 65 :=
      separate (by decide) (by decide) (by decide)
    exact ⟨fun j hj => full j (hj.trans_le bound), separate (by decide) (by decide) (by decide)⟩
  rw [len, count, length]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
