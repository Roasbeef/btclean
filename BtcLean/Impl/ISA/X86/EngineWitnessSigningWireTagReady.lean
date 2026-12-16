import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagFrame

/-!
  # The x86-64 binary writer after allocation

  Checked claims:
  * Both sets of caller words and the measured method survive the allocation.
  * The resumed writer holds a fresh four-byte slice and the complete earlier SHA stream.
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

variable {sp : Word} {origin : Memory}

/-- All inputs for the real fast encoder follow from the nested
size computation and the reached allocator response. -/
structure TagReady (origin : Memory) (p : Permissions) (method : UInt8)
    (prior : List UInt8) (b : State) : Prop where
  /-- The running digest and its linked methods are still live. -/
  data : ReleaseData origin b.mem prior
  /-- The earlier driver frame has not changed. -/
  upper : CallbackSlots b.mem
  /-- All writer arguments and the method remain live. -/
  slots : TagSlots method b.mem
  /-- The original length is available for the next call. -/
  saved : readLE b.mem (tagSP + 80) 8 = 4
  /-- The response reaches the checked continuation. -/
  pc : b.pc = btcdAMD64BinaryWriteBase + 124
  /-- The caller's measured stack and goroutine are restored. -/
  caller : b.regs 4 = tagSP ∧ b.regs 5 = tagSP + 200 ∧
    b.regs 14 = 0x6000 ∧ b.regs 46 = 0 ∧ b.regs 47 = 0
  /-- The return register contains the address of the fresh object. -/
  ptr : b.regs 0 = tagPtr
  /-- Four readable and writable bytes are reserved there. -/
  fresh : Allocated p tagKeep (tagSP - 8) tagPtr 4

/-- Each admitted grant preserves the measured caller and its original
inputs. The upper method word survives both allowed memory changes. -/
theorem TagGrant.resumeAt (grant : TagGrant p scratch k b)
    (req : TagRequest origin method prior k)
      : TagReady origin p method prior b ∧ b.fsBase = k.fsBase := by
  obtain ⟨top, base, gor, l, h⟩ := req.caller
  obtain ⟨_, sp, bp, thread, fs, lo, hi, _⟩ := grant.caller
  have stack := clobber_frame k.mem scratch (tagSP - 8)
  have effect : Framed (clobber k.mem scratch (tagSP - 8)) b.mem tagPtr 4 := by
    rw [grant.mem]
    exact LegacyBuffer.clear_frame _ _ _
  have data := req.data.stack stack (by decide) (by decide)
  obtain ⟨upper, slots⟩ := methodBytes_slots effect (req.upper.keep stack (by decide))
    (req.slots.keep stack (by decide))
  refine ⟨⟨data.methodBytes effect, upper, slots, ?_, grant.pc, ⟨by rw [sp, top]; decide,
    bp.trans base, thread.trans gor, lo.trans l, hi.trans h⟩, grant.result, grant.fresh⟩, fs⟩
  rw [effect _ _ (separate (by decide) (by decide) (by decide)),
    stack _ _ (separate (by decide) (by decide) (by decide)), req.saved]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
