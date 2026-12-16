import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockUpdate
import BtcLean.Impl.ISA.X86.ExecuteWireDeferReturn

/-!
  # The live x86-64 encoder and its caller

  Checked claims:
  * The retained images, receiver and writer survive local stack changes.
  * The original caller contributes the byte allocation routine and descriptor.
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

/-- The earlier grants and hash methods retain every original permission. -/
theorem wirePrior (space : TxCopy.Buffers permissions body) :
    permissions.Within (hashAccess space.outputs.grant) := by
  have orig := CloneOutput.prior space
  exact ⟨fun a seen => .inl (orig.1 a seen), orig.2⟩

/-- The transaction writer keeps its active digest, its pool and the
original linked byte allocator in the same memory. -/
structure ReleaseData (origin : Memory) (m : Memory) (prior : List UInt8) : Prop where
  /-- The actual writer contains the complete transmitted prefix. -/
  ready : WireWriter m prior
  /-- The pool and the method suffix code have the original mappings. -/
  pool : PoolImages m
  /-- The original selection supplies the allocator and element type. -/
  code : PatternCode m
  /-- The caller and original engine survive the body and all later writes. -/
  history : HashFrame origin m 452

/-- Later stores extend the original frame without reloading any caller state. -/
theorem ReleaseData.extendHistory (data : ReleaseData origin m prior)
    (frame : HashFrame m heap 392) : HashFrame origin heap 452 :=
  fun a k stack ptr => (frame a k stack (ptr.storeField 0 392 (by decide))).trans
    (data.history a k stack ptr)

/-- The serializer's own checked body entry supplies the allocator
through the same frame as the output and lock-time writes. -/
theorem BodyReturned.resources (done : BodyReturned tx i hash sig method ptr q z)
    (code : PatternCode q.mem) : ReleaseData q.mem z.mem (Codec.encode done.ctx.effective) :=
  ⟨done.ready, done.pool, code.after (done.ctx.frame.kept (by decide)),
    fun a k stack ptr => done.ctx.frame a k stack (ptr.storeField 0 392 (by decide))⟩

/-- Writes confined to the active driver stack preserve the writer,
its current hash state and the installed methods and descriptors. -/
theorem ReleaseData.stack (data : ReleaseData origin m prior) (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ (signingSP + 48).toNat) :
    ReleaseData origin heap prior := by
  have effect : HashFrame m heap 392 := by
    intro a k stack _
    have bound : (signingSP + 48).toNat = 0x7000 + (shaScratch driverSP + 160) := by decide
    have field := stack.storeField (sp.toNat - 0x7000) n (by omega)
    have eq : (0x7000 : Word) + word (sp.toNat - 0x7000) = sp := by
      change word 0x7000 + word _ = sp
      unfold word
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
      rfl
    rw [eq] at field
    exact frame _ _ field
  have kept := effect.kept (by decide)
  refine ⟨data.ready.after effect ?_ ?_, data.pool.after kept, data.code.after kept,
    data.extendHistory effect⟩
  · exact frame _ _ (separate (by omega) (by decide) (.inl (hi.trans (by decide))))
  exact data.ready.stream.after frame
    (separate (by omega) (by decide) (.inl (hi.trans (by decide))))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
