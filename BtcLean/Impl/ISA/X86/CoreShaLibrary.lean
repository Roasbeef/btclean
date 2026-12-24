import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.Core.ShaAbsorb
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Serialize.CompactSize
import BtcLean.Serialize.Codec

/-!
  # The hash services called by x86-64 SignatureHash

  SignatureHash calls six linked functions: the CSHA256 constructor,
  Write, Finalize and Reset, the CompactSize writer and the output
  serializer. Their code stays outside the proof. This contract gives
  the caller obligations and the effect of each one for any receiver,
  stack and source address.

  A call may change its receiver, its result buffer and the 4 KiB
  below the return link. It keeps the SysV callee-saved registers and
  the thread base and returns with DF clear. Nothing is assumed about
  the caller-saved registers except the documented results in RAX.

  Checked claims:
  * The six entries have distinct linked addresses, so the program
    counter selects one service.
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize

/-- The six linked functions reached from SignatureHash. -/
inductive Service where
  /-- CSHA256::CSHA256. -/
  | construct
  /-- CSHA256::Write. -/
  | write
  /-- CSHA256::Finalize. -/
  | finalize
  /-- CSHA256::Reset. -/
  | reset
  /-- WriteCompactSize for a HashWriter. -/
  | count
  /-- SerializeMany for the amount and script of one output. -/
  | output
  deriving DecidableEq

/-- The linked entry of each service. -/
def Service.base : Service → Word
  | .construct => coreAMD64Sha256CtorBase
  | .write => coreAMD64Sha256WriteBase
  | .finalize => coreAMD64Sha256FinalizeBase
  | .reset => coreAMD64Sha256ResetBase
  | .count => coreAMD64WriteCompactSizeBase
  | .output => coreAMD64OutputWriterBase

/-- The linked bytes of each service. -/
def Service.code : Service → Array (BitVec 8)
  | .construct => coreAMD64Sha256Ctor
  | .write => coreAMD64Sha256Write
  | .finalize => coreAMD64Sha256Finalize
  | .reset => coreAMD64Sha256Reset
  | .count => coreAMD64WriteCompactSize
  | .output => coreAMD64OutputWriter

/-- The entry address identifies the service. -/
theorem Service.base_inj {a b : Service} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

/-- The script length encoded by a prevector header. Lengths above 28
use the external form with a bias of 29. -/
def scriptLength (m : Memory) (obj : Word) : Nat :=
  let size := (readLE m (obj + 28) 4).toNat
  if size ≤ 28 then size else size - 29

/-- The script bytes start in the header or at its external pointer. -/
def scriptData (m : Memory) (obj : Word) : Word :=
  if (readLE m (obj + 28) 4).toNat ≤ 28 then obj else readLE m obj 8

/-- The bytes that the output serializer appends for the amount in RSI
and the script object in RDX. -/
def outputBytes (m : Memory) (amount obj : Word) : List UInt8 :=
  Codec.encode (UInt64.ofBitVec amount) ++
    CompactSize.encode (UInt64.ofNat (scriptLength m obj)) ++
    ShaReply.argument m (scriptData m obj) (word (scriptLength m obj))

/-- The private stack below the return link and the link itself. -/
def Below (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 4 - 4096) 4104 a n

/-- The conditions shared by every entry. RDI is the receiver. -/
structure Entry (p : Permissions) (s : State) (k : Service) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = k.base
  /-- The linked bytes are mapped and executable. -/
  text : Mapped k.base k.code s.mem ∧ UserSpan p.executable k.base k.code.size
  /-- The stack has the SysV alignment after the call. -/
  aligned : (s.regs 4).toNat % 16 = 8
  /-- The return link is readable and canonical. -/
  link : UserSpan p.readable (s.regs 4) 8 ∧ (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The service may use 4 KiB below the link. -/
  scratch : UserSpan p.readable (s.regs 4 - 4096) 4096 ∧
    UserSpan p.writable (s.regs 4 - 4096) 4096
  /-- The receiver is readable, writable and apart from that stack. -/
  receiver : UserSpan p.readable (s.regs 7) 104 ∧ UserSpan p.writable (s.regs 7) 104 ∧
    Below s (s.regs 7) 104

/-- A source range can be read and overlaps nothing that the call writes. -/
def Source (p : Permissions) (s : State) (a : Word) (n : Nat) : Prop :=
  UserSpan p.readable a n ∧ DisjointRead (s.regs 7) 104 a n ∧ Below s a n

/-- The further conditions of each service. -/
def Service.needs (p : Permissions) (s : State) : Service → Prop
  | .construct | .reset | .count => True
  | .write => Source p s (s.regs 6) (s.regs 2).toNat
  | .finalize => UserSpan p.writable (s.regs 6) 32 ∧ DisjointRead (s.regs 7) 104 (s.regs 6) 32 ∧
      Below s (s.regs 6) 32
  | .output => Source p s (s.regs 2) 32 ∧
      Source p s (scriptData s.mem (s.regs 2)) (scriptLength s.mem (s.regs 2))

/-- The ranges that each service may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .finalize => [(s.regs 4 - 4096, 4096), (s.regs 7, 104), (s.regs 6, 32)]
  | _ => [(s.regs 4 - 4096, 4096), (s.regs 7, 104)]

/-- The receiver takes in exactly these bytes, whatever it held before. -/
def Absorbed (s t : State) (input : List UInt8) : Prop :=
  ∀ bytes, Core.Sha.Buffered s.mem (s.regs 7) bytes → bytes.length + input.length < 2 ^ 64 →
    Core.Sha.Buffered t.mem (s.regs 7) (bytes ++ input)

/-- What each service computes. Write and Reset also return the receiver. -/
def Service.effect (s t : State) : Service → Prop
  | .construct => Core.Sha.Buffered t.mem (s.regs 7) []
  | .reset => Core.Sha.Buffered t.mem (s.regs 7) [] ∧ t.regs 0 = s.regs 7
  | .write => Absorbed s t (ShaReply.argument s.mem (s.regs 6) (s.regs 2)) ∧ t.regs 0 = s.regs 7
  | .count => Absorbed s t (CompactSize.encode (UInt64.ofBitVec (s.regs 6)))
  | .output => Absorbed s t (outputBytes s.mem (s.regs 6) (s.regs 2))
  | .finalize => ∀ bytes, Core.Sha.Buffered s.mem (s.regs 7) bytes →
      ShaReply.argument t.mem (s.regs 6) 32 = Sha256.sha256 bytes

/-- The SysV return from a service. -/
structure Back (s t : State) : Prop where
  /-- Control resumes at the pushed link. -/
  pc : t.pc = readLE s.mem (s.regs 4) 8
  /-- The link is popped. -/
  top : t.regs 4 = s.regs 4 + 8
  /-- RBX, RBP and R12 to R15 keep their values. -/
  kept : ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = s.regs j
  /-- The thread base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false

/-- The contract for the six services. The effect is the one of the
service at the current program counter. -/
def library (p : Permissions) : Library where
  ready s := ∃ k, Entry p s k ∧ k.needs p s
  reply s t := Back s t ∧ ∀ k : Service, s.pc = k.base → Changes (k.writes s) s.mem t.mem ∧
    k.effect s t

/-- One reply for a given final memory. -/
private def respond (s : State) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then s.regs 7
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem respond_back (s : State) (m : Memory) : Back s (respond s m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies {p : Permissions} {s : State} (h : (library p).ready s) :
    ∃ t, (library p).reply s t := by
  obtain ⟨k, entry, needs⟩ := h
  suffices ∃ m, Changes (k.writes s) s.mem m ∧ k.effect s (respond s m) by
    obtain ⟨m, writes, effect⟩ := this
    refine ⟨respond s m, respond_back s m, fun j pc => ?_⟩
    obtain rfl := Service.base_inj (entry.pc.symm.trans pc)
    exact ⟨writes, effect⟩
  have absorbs (input : List UInt8) :
      Changes [(s.regs 4 - 4096, 4096), (s.regs 7, 104)] s.mem
        (Core.Sha.absorb s.mem (s.regs 7) input) ∧
      Absorbed s (respond s (Core.Sha.absorb s.mem (s.regs 7) input)) input :=
    ⟨Changes.framed (Core.Sha.absorbFramed _ _ _) (by simp),
      fun _ prior fits => prior.absorb fits⟩
  have fresh : Changes [(s.regs 4 - 4096, 4096), (s.regs 7, 104)] s.mem
      (Core.Sha.reset s.mem (s.regs 7)) :=
    Changes.framed (Core.Sha.resetFramed _ _) (by simp)
  cases k with
  | construct => exact ⟨_, fresh, Core.Sha.reset_buffered _ _⟩
  | reset => exact ⟨_, fresh, Core.Sha.reset_buffered _ _, rfl⟩
  | write => exact ⟨_, (absorbs _).1, (absorbs _).2, rfl⟩
  | count => exact ⟨_, absorbs _⟩
  | output => exact ⟨_, absorbs _⟩
  | finalize =>
    refine ⟨Core.Sha.finalize s.mem (s.regs 7) (s.regs 6), ?_, fun bytes prior => ?_⟩
    · have size : (Sha256.stateBytes (Core.Sha.finish s.mem (s.regs 7))).length = 32 := by
        simp [Sha256.stateBytes, Sha256.wordBytes]
      have digest := Core.Sha.installFramed s.mem (s.regs 6)
        (Sha256.stateBytes (Core.Sha.finish s.mem (s.regs 7)))
      rw [size] at digest
      exact (Changes.framed digest (by simp [Service.writes])).trans
        (Changes.framed (Core.Sha.finalizeFramed _ _ _) (by simp [Service.writes]))
    · have len := Sha256.sha256_length bytes
      exact ShaReply.reads (by rw [len]; rfl) (by rw [len]; decide)
        (prior.digest needs.2.1)

end BtcLean.Impl.ISA.X86.CoreSha
