import BtcLean.Impl.ISA.X86.EngineWitnessZeroStore

/-!
  # The x86-64 caller after the direct key check

  Only the depth and private handler frames change during the two pops
  and key check. The previous Step frame and engine make the same reads.

  Checked claims:
  * The empty stack, dispatcher, legacy fields and selected transaction survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The direct encoding check leaves the original engine fields, empty
stack and caller links available to CHECKSIG's stack update. -/
theorem ZeroEncodingCall.origin (entry : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (call : CheckSigCall m sig h ⟨op, []⟩ key z a)
    (back : EncodingReturned permissions (checkFrame + 240) t e)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags) :
    SigOrigin a e (btcdFlagArgument flags) := by
  obtain ⟨held, _, saved, _⟩ := entry.held pops call back
  have higher : EqualKept a.mem e.mem := fun x n span gap depth =>
    (held _ _ span gap).trans (pops.path.keep
      (gap.storeField (checkFrame.toNat - 0x7000) 1400 (by decide)) depth)
  obtain ⟨_, _, _, _, _, _, _, head, _⟩ := id call
  obtain ⟨_, _, _, _, _, fs, lo, hi, _⟩ := id back
  obtain ⟨_, _, tls, l, b⟩ := entry.frame
  refine ⟨higher, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, saved, fs.trans tls, lo.trans l, hi.trans b⟩
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.1
  · exact (held _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans pops.empty.2
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.2.2
  · exact (held _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans taproot
  exact (held _ _ (priorSpan (by decide))
    (separate (by decide) (by decide) (by decide))).trans (by simpa using wordAt)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
