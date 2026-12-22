import BtcLean.Impl.ISA.X86.EngineWitnessRemovalCall

/-!
  # The two buffers at the x86-64 removal call

  Checked claims:
  * The actual program argument contains all 25 script bytes.
  * The signature argument retains the final method byte, the
    unlocking script's original capacity and every selected byte.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j : State}

/-- The removal routine receives the entire signature with its
original capacity and the locking script from the selected coin. -/
structure RemovalInputs (out j : State) (h : List UInt8) (signature : Script.Token) : Prop where
  /-- The program is the original 25-byte locking script. -/
  program : j.regs 0 = 0x9000 ∧ j.regs 3 = 25 ∧ j.regs 1 = 25
  /-- Each byte comes from the selected locking script. -/
  bytes : ∀ n (hn : n < (Script.payToPubKeyHashScript h).length),
    j.mem (j.regs 0 + word n) = (Script.payToPubKeyHashScript h)[n].toBitVec
  /-- The three signature words are exactly the earlier parser arguments. -/
  original : j.regs 7 = out.regs 7 ∧ j.regs 6 = out.regs 6 ∧ j.regs 8 = out.regs 8
  /-- The passed signature is nonempty, readable and bounded. -/
  full : ParserSlice j.mem (j.regs 7) (j.regs 6) signature.data
  /-- The signature's length stays within its original capacity. -/
  capacity : (j.regs 6).toNat ≤ (j.regs 8).toNat

/-- Both invocation frames lie below the caller's live receiver. -/
theorem RemovalEntry.frame (invoke : RemovalEntry r x j) (step : LegacyMethod r x) :
    Framed r.mem j.mem removalSP 200 := by
  intro a n gap
  have lower : DisjointRead removalSP 184 a n := gap.storeField 0 184 (by decide)
  have upper : DisjointRead methodSP 32 a n := gap.storeField 168 32 (by decide)
  exact (invoke.call.frame _ _ lower).trans (step.frame _ _ upper)

/-- All six loaded arguments and both payloads come from the original
program and the complete signature in the active parser. -/
theorem RemovalEntry.inputsWith (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (start : SigVerifierCall q r)
    (fields : VerifierFields out r.mem (r.regs 0 + 8) (method.toBitVec.zeroExtend 64))
    (full : ParserSlice r.mem (out.regs 7) (out.regs 6) signature.data)
    (apart : DisjointRead removalSP 200 (out.regs 7) signature.data.length)
    (limit : (out.regs 6).toNat ≤ (out.regs 8).toNat)
    (bytes : ∀ n (hn : n < (Script.payToPubKeyHashScript h).length),
      r.mem (0x9000 + word n) = (Script.payToPubKeyHashScript h)[n].toBitVec)
    (size : h.length = 20) : RemovalInputs out j h signature := by
  obtain ⟨ax, bx, cx⟩ := invoke.call.program
  obtain ⟨di, si, cap⟩ := invoke.call.signature
  have before (off : Nat) (bound : off + 8 ≤ 112) :
      readLE x.mem (x.regs 0 + word off) 8 = readLE r.mem (r.regs 0 + 8 + word off) 8 := by
    rw [step.receiver]
    apply step.frame
    rw [start.2.1]
    have apart : DisjointRead methodSP 32 (resultSP + 424 + 8) 112 :=
      separate (by decide) (by decide) (by decide)
    exact apart.field off 8 bound
  rw [start.2.1] at fields before
  obtain ⟨_, raw, _, _, code, _⟩ := fields
  have ptr : j.regs 0 = 0x9000 := ax.trans ((before 80 (by decide)).trans code.1)
  have first : j.regs 7 = out.regs 7 := di.trans ((before 8 (by decide)).trans raw.1)
  have len : j.regs 6 = out.regs 6 := si.trans ((before 16 (by decide)).trans raw.2.1)
  have room : j.regs 8 = out.regs 8 := cap.trans ((before 24 (by decide)).trans raw.2.2)
  refine ⟨⟨ptr, bx.trans ((before 88 (by decide)).trans code.2.1),
    cx.trans ((before 96 (by decide)).trans code.2.2)⟩, ?_, ⟨first, len, room⟩, ?_, ?_⟩
  · rw [ptr]
    have gap : DisjointRead removalSP 200 0x9000 (Script.payToPubKeyHashScript h).length := by
      rw [keyHashLength size]
      exact separate (by decide) (by decide) (by decide)
    exact fun n hn => ((invoke.frame step).byte gap hn).trans (bytes n hn)
  · rw [first, len]
    exact ⟨full.1, full.2.1, fun n hn => ((invoke.frame step).byte apart hn).trans
      (full.2.2.1 n hn), full.2.2.2⟩
  rw [len, room]
  exact limit

/-- The clear-flag parser supplies the same capacity and complete byte slices. -/
theorem RemovalEntry.inputs (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : q.regs 7 = 0) : RemovalInputs out j h signature := by
  obtain ⟨start, _, _, fields⟩ := route.receiver copy built back choice run ok
  have full := (route.slices copy built back choice run entry unlock).2
  have apart := (entry.separatedAt (atAddr := removalSP) (count := 200) unlock
    (separate (by decide) (by decide) (by decide))).2
  refine invoke.inputsWith step start fields full apart ?_ ?_ size
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, capacity⟩ := entry.path.2.1
    obtain ⟨_, _, _, _, _, limit⟩ := entry.context.call.words
    rw [entry.sigBytes.1, capacity, limit]
    exact unlock.signatureSpace
  have bytes := route.program copy built back choice run entry size ok
  rw [start.2.1] at bytes fields
  have code : readLE r.mem (resultSP + 424 + 88) 8 = 0x9000 := fields.2.2.2.2.1.1
  rwa [code] at bytes

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
