import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamReply

/-!
  # The writer preserves its source and return

  Checked claims:
  * The modeled service may change its private stack, four
    argument slots and digest object. All other reads agree.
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


/-- The service never writes the link between its lower stack
and its four possible argument spills. -/
def StreamFrame (m heap : Memory) (sp ptr : Word) : Prop :=
  ∀ a n, DisjointRead 0x7000 (shaScratch sp) a n → DisjointRead (sp + 8) 32 a n →
    DisjointRead ptr 120 a n → readLE heap a n = readLE m a n

/-- Both pending-block cases keep all argument spills inside the
four designated words above the link. -/
theorem streamSpills_frame (s : State) (m : Memory) :
    Framed m (streamSpills s m) (s.regs 4 + 8) 32 := by
  intro addr n gap
  have separate (off : Nat) (fits : off + 8 ≤ 32) :
      DisjointRead (s.regs 4 + word (8 + off)) 8 addr n := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact gap.storeField off 8 fits
  dsimp only [streamSpills]
  split
  · erw [(separate 16 (by decide)).read_store, (separate 0 (by decide)).read_store,
      (separate 8 (by decide)).read_store]
  erw [(separate 24 (by decide)).read_store, (separate 16 (by decide)).read_store,
    (separate 0 (by decide)).read_store, (separate 8 (by decide)).read_store]

/-- The writer effect excludes reads disjoint from all three regions. -/
theorem streamMemory_frame (scratch : Memory) (s : State) :
    StreamFrame s.mem (streamMemory scratch s) (s.regs 4) (s.regs 0) := by
  intro a n lower upper data
  rw [streamMemory, clobber_frame _ _ _ _ _ lower, streamSpills_frame _ _ _ _ upper,
    ShaStream.write_frame _ _ _ _ _ _ data]

/-- The argument bytes still agree with the measured slice after
the write, including an empty slice. -/
theorem ShaWriteRequest.source (req : ShaWriteRequest p link prior payload s)
    (frame : StreamFrame s.mem heap (s.regs 4) (s.regs 0)) :
    ShaReply.argument heap (s.regs 3) (s.regs 1) = payload := by
  rw [← req.argument, ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  have eq := frame _ _ (req.lower.field j.val 1 (by omega))
    (req.upper.field j.val 1 (by omega))
    (req.receiver.symm ▸ req.separate.field j.val 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  exact congrArg UInt8.ofBitVec (by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
