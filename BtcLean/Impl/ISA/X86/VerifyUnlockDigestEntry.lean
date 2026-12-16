import BtcLean.Impl.ISA.X86.VerifyUnlockDigestFrame

/-!
  # The two x86-64 Finalize entries

    Both Finalize calls use the context at +624 and the original
  checker buffer. Each invocation requires a fresh check of the
  measured target, ABI, link and disjoint memory ranges.

  Checked claims:
  * Each measured caller provides the exact writable result and live SHA receiver.
  * The receiver, destination, aligned link and all 4096 scratch bytes are separate.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

/-- Registers and thread state needed after the first Finalize. -/
def DigestRegs (s : State) : Prop :=
  s.regs 4 = hashSP ∧ s.regs 3 = digestBuffer ∧ s.regs 13 = writerContext ∧
    s.fsBase = 0x6000 ∧ s.directionFlag = false

/-- The permitted Finalize call names the original writer and exact
32-byte result buffer. Its scratch and receiver cannot overlap. -/
structure DigestEntry (call : State) (link : Word) : Prop where
  /-- The linked method is mapped and executable. -/
  text : call.pc = coreAMD64Sha256FinalizeBase ∧
    Mapped coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize call.mem ∧
    UserSpan permissions.executable coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize.size
  /-- The aligned stack has a readable, canonical link. -/
  stack : call.regs 4 = writerLink ∧ (call.regs 4).toNat % 16 = 8 ∧
    UserSpan permissions.readable (call.regs 4) 8 ∧
    readLE call.mem (call.regs 4) 8 = link ∧ link.toNat < 2 ^ 47
  /-- The original thread is live with DF clear. -/
  thread : call.fsBase = 0x6000 ∧ call.directionFlag = false
  /-- The service can use all scratch bytes below its link. -/
  scratch : UserSpan permissions.readable (scratchAt (call.regs 4)) 4096 ∧
    UserSpan permissions.writable (scratchAt (call.regs 4)) 4096 ∧
    DisjointRead (scratchAt (call.regs 4)) 4096 (call.regs 4) 8
  /-- The writer receiver is readable, writable and above the stack. -/
  receiver : call.regs 7 = writerContext ∧ UserSpan permissions.readable (call.regs 7) 104 ∧
    UserSpan permissions.writable (call.regs 7) 104 ∧
    DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 7) 104
  /-- The result is separate from the receiver, scratch and link. -/
  destination : call.regs 6 = digestBuffer ∧ UserSpan permissions.writable (call.regs 6) 32 ∧
    DisjointRead (call.regs 7) 104 (call.regs 6) 32 ∧
    DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 6) 32
  /-- The caller keeps both original pointers in saved registers. -/
  kept : call.regs 3 = digestBuffer ∧ call.regs 13 = writerContext

/-- The two measured Finalize sites supply the same accessible ranges
and a return address read from the reached call's actual stack. -/
theorem OutputImages.digestEntry (h : OutputImages s.mem)
    (thread : s.fsBase = 0x6000 ∧ s.directionFlag = false) (writer : s.regs 13 = writerContext)
    (path : CheckedTrace permissions s call)
    (step : DigestCall m hashSP s.fsBase s.regs coreAMD64Sha256FinalizeBase
      link writerContext digestBuffer call)
    (dst : call.regs 6 = digestBuffer) (user : link.toNat < 2 ^ 47) :
    DigestEntry call link := by
  obtain ⟨code, ex⟩ := h.2.1
  obtain ⟨pc, fs, mem, top, bx, ctx, obj⟩ := step
  refine ⟨⟨pc, Eval.preserve path code ex, ex⟩, ?_,
    ⟨fs.trans thread.1, path.direction.trans thread.2⟩, ?_, ?_, ?_,
    ⟨bx, ctx.trans writer⟩⟩
  · rw [top, mem, Scan.read_eight]
    exact ⟨rfl, by decide, readable (by decide), rfl, user⟩
  · rw [top]
    exact ⟨readable (by decide), writable (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj]
    exact ⟨rfl, readable (by decide), writable (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  rw [top, obj, dst]
  exact ⟨rfl, writable (by decide) (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The method-one caller supplies the measured Finalize images. -/
theorem digestEntry (h : OutputSource body i coin s.mem)
    (thread : s.fsBase = 0x6000 ∧ s.directionFlag = false) (writer : s.regs 13 = writerContext)
    (path : CheckedTrace permissions s call)
    (step : DigestCall m hashSP s.fsBase s.regs coreAMD64Sha256FinalizeBase
      link writerContext digestBuffer call)
    (dst : call.regs 6 = digestBuffer) (user : link.toNat < 2 ^ 47) :
    DigestEntry call link :=
  h.images.digestEntry thread writer path step dst user

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
