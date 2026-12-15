import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingSecond

/-!
  # Returning to EvalChecksig after the public-key test

  The flags-clear path uses just two stores, the original call
  link and the callee's TLS guard. The same checked state that
  holds the guard supplies the saved link at return.

  Checked claims:
  * The public-key helper uses its actual 32-byte call area.
  * Its true encoding result reaches +685 with the inputs intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The public-key check with flags off takes the linked success
branch, tests the guard and returns to +685 with EAX equal to one. -/
theorem EncodingCall.checkedKey
    (call : EncodingCall coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) slot signed keyEntry)
    (code : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding keyEntry.mem) :
    ∃ result, Encoded coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) slot signed keyEntry result := by
  let frame : Word := helperSP - 32
  have ex : UserSpan permissions.executable coreAMD64CheckPubKeyEncodingBase
      coreAMD64CheckPubKeyEncoding.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, middle, path, pc, fs, mem, top, ok, keep⟩ :=
    keyFlags (sp := frame) (f := keyEntry.flags) (fs := keyEntry.fsBase)
      code ex (by rw [call.frame.1]; unfold frame; decide) call.args.2
      (by rw [call.frame.2.1]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.pc] at path
  have trace : CheckedTrace permissions keyEntry middle := path
  have seg := fs.trans call.frame.2.1
  have changes : Scan.Framed signed.mem middle.mem findSP 192 := by
    intro a k gap
    have low : DisjointRead (frame + 8) 8 a k := gap.storeField 168 8 (by decide)
    have hi : DisjointRead (helperSP - 8) 8 a k := gap.storeField 184 8 (by decide)
    rw [mem, low.read_store, call.mem, hi.read_store]
  have canary : readLE middle.mem (frame + 8) 8 =
      readLE middle.mem (middle.fsBase + 40) 8 := by
    rw [seg, changes (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide)),
      mem, call.frame.2.1, Scan.read_eight, call.mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  have link : readLE middle.mem (frame + 24) 8 = coreAMD64EvalCheckSigBase + 685 := by
    rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), call.mem]
    exact Scan.read_eight _ _ _
  obtain ⟨before, result, steps, decoded, ret, target, same, tls, rsp, ax, preserved⟩ :=
    keyReturn (f := middle.flags) (Eval.preserve trace code ex) ex top ok (readable (by decide))
      (by rw [seg]; exact readable (by decide)) canary (by rw [link]; decide)
  rw [← pc] at steps
  have run : CheckedTrace permissions middle result := steps.tail ret
  exact ⟨result, call, ⟨middle, trace, before, result, steps, decoded, ret, rfl⟩,
    target.trans link, ax, ⟨by rw [rsp]; unfold frame; decide, tls.trans seg,
      run.direction.trans (trace.direction.trans call.frame.2.2)⟩,
    by rw [same]; exact changes,
    fun j hj => (preserved j hj).trans ((keep j hj).trans (call.saved j hj))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
