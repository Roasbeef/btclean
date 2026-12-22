import BtcLean.Impl.ISA.X86.EngineWitnessDispatchControls
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchReady

/-!
  # The signed Boolean reaches Step

  Checked claims:
  * The checked store, room test, header stores and three returns retain the fresh byte.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.Btcd.RiscV (readByte)

/-- Three checked returns carry the actual Boolean result to the
end-of-script test. The active stack retains the sole verified byte. -/
structure TrueStep (m : Memory) (i : Nat) (sig hash : List UInt8) (a y f z : State)
    (init : Nat → Word := Split.regs i (Script.payToPubKeyHashScript hash))
    (bits : Word := 0) : Prop where
  /-- CHECKSIG used the original carrier frame. -/
  origin : SigOrigin a y bits
  /-- The handler stored a one-byte slice then returned nil. -/
  stored : SigStoredAt a y f acceptedPtr 1
  /-- Both enclosing methods returned to Step. -/
  leave : EqualReturns f z
  /-- External program and memory agree with the original image. -/
  kept : Core.Heap.Preserved live old 296 m z.mem
  /-- The original constructor and terminal engine fields are present. -/
  controls : SigControls m i sig hash z init
  /-- The main stack has depth one with the true byte in slot zero. -/
  stack : SliceAt z.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt z.mem (window 2) acceptedPtr 1 1
  /-- The actual backing byte remains one. -/
  one : z.mem acceptedPtr = 1

/-- The fresh byte supplies the stack header. The checked handler
returns through the real dispatcher and method links, retaining the
original engine, selected program and new backing. -/
theorem TrueReady.publishWith {init : Nat → Word} {bits : Word}
    (ready : TrueReady a g y bits)
    (call : CheckSigCall m sig hash signature key v a)
    (code : CheckSigCode a.mem) (fixed : SigConstructor m init sig a.mem)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) : ∃ f z, TrueStep m i sig hash a y f z init bits := by
  obtain ⟨_, _, _, _, _, _, entry⟩ := call.1
  have orig := ready.origin
  obtain ⟨t, placed⟩ := orig.placeWith (addr := acceptedPtr) (width := 1) code
    ((DigestLayout.setupIn ok).after entry.kept)
    ⟨by rw [ready.pc]; decide, y, .refl, ready.pc, ready.caller.1, ready.caller.2, rfl,
      rfl, rfl, ready.args.1, ready.args.2.1, ready.args.2.2, rfl⟩
  obtain ⟨f, stored⟩ := placed.exitWith ready.link orig code
  obtain ⟨z, run⟩ := stored.leaveWith orig call (DigestLayout.dispatchCodeIn ok)
  refine ⟨f, z, orig, stored, run, ?_, ?_, ?_, ?_⟩
  · rw [run.memory]
    exact stored.keptWith orig call
  · have done := (stored.higherWith orig).controlsWith (i := i) call size fixed
    obtain ⟨early, context, last, count⟩ := done
    exact ⟨by rw [run.memory]; exact early, by rw [run.memory]; exact context,
      by rw [run.memory]; exact last, by rw [run.memory]; exact count⟩
  · rw [run.memory]
    exact stored.fieldsWith orig
  have byte : readLE f.mem acceptedPtr 1 = readLE y.mem acceptedPtr 1 := by
    rw [stored.2.2.2.2.2.2.2.2.2.2, StackPush.read]
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [run.memory]
  rw [readByte, readByte, ready.one] at byte
  simpa using congrArg (BitVec.truncate 8) byte

/-- The clear-flag caller reaches Step with the verified byte in slot zero. -/
theorem TrueReady.publish (ready : TrueReady a g y)
    (call : CheckSigCall m sig hash signature key v a)
    (code : CheckSigCode a.mem) (fixed : FromConstructor m i sig hash a.mem)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) : ∃ f z, TrueStep m i sig hash a y f z :=
  ready.publishWith call code fixed ok size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
