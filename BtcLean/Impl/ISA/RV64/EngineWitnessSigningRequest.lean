import BtcLean.Impl.ISA.RV64.ExecuteSigningBuffer
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReply

/-!
  # The regular signing buffer request

  Checked claims:
  * The linked trampoline takes the actual array descriptor to newobject.
  * The array size and element come from mapped type bytes.
  * The stack bound and saved link survive the preceding transaction edits.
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

variable {y z j s w : State} {h bytes : List UInt8}

/-- The regular signing method requests a new array after the input slice
decision. No allocator reply or digest is required to reach this call. -/
structure SigningRequest (w a : State) : Prop where
  /-- The checked caller reaches the allocation site. -/
  trace : CheckedTrace permissions w a
  /-- The checked link and descriptor distinguish the regular allocation. -/
  call : ObjectCall permissions signingSP 0x6000 (btcdRV64CalcSignatureHashBase + 472)
    btcdRV64SingleTypeBase btcdRV64SingleType 32 a
  /-- The two installed type descriptors establish the byte array layout. -/
  typed : SingleInfo a.mem btcdRV64SingleTypeBase btcdRV64ByteTypeBase
  /-- Neither the call nor the trampoline writes memory. -/
  mem : a.mem = w.mem
  /-- The original goroutine's stack guard is unchanged. -/
  guard : readLE a.mem (0x6000 + 16) 8 = 0x7000
  /-- The calling verifier's link remains in the signing frame. -/
  saved : readLE a.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76

/-- The reached caller's original mappings, count and guard supply
the typed newobject request at the regular continuation. -/
theorem SigningReady.request
    (site : LegacyHashAt m body i h bytes method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned ptr code v t)
    (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w) :
    ∃ a, SigningRequest w a := by
  have keep := ready.kept entry copied exit cut
  have img := site.code.after keep
  have run := site.runtime.after keep
  have array := site.helpers.single.after keep
  have info := SingleInfo.rv64 array.1 run.byte.1
  obtain ⟨a, trace, pc, link, sp, g, arg, mem⟩ :=
    signingBuffer (r := w.regs) img.1 img.2.1 run.allocateJump.1 run.allocateJump.2.1
  rw [← ready.pc] at trace
  refine ⟨a, trace, ?_, by rw [mem]; exact info, mem, ?_, ?_⟩
  · refine ⟨pc, link, sp.trans ready.caller.1, g.trans ready.caller.2, arg, ?_⟩
    rw [arg, mem]
    exact ⟨run.allocate.1, run.allocate.2.1, array.1, array.2.1, info.size⟩
  · rw [mem]
    exact (keep _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      site.guard
  rw [mem]
  exact (ready.frame.slots copied.slots).1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
