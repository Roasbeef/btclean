import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.Core.Bip143.OutputBytes
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Serialize.CompactSize
import BtcLean.Serialize.Codec

/-!
  # The services called by RV64 SignatureHash

  SignatureHash calls the CSHA256 constructor, Write, Finalize and
  Reset, the CompactSize writer, the output serializer, memcpy and
  memset. Their code stays outside the proof. This contract gives the
  caller obligations and the effect of each one for any receiver, stack
  and source address.

  A call may change its receiver, its result buffer and the 4 KiB
  below the stack pointer. It keeps the callee-saved registers. Nothing
  is assumed about the caller-saved registers except the documented
  results in A0.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Core.Bip143 (scriptLength scriptData outputBytes)
open Core.Sha (Absorbed Buffered)

/-- A source range can be read and overlaps nothing that the call
writes. The call writes the `n` bytes at A0. -/
def Source (p : Permissions) (s : State) (a : Word) (k n : Nat) : Prop :=
  Span p.readable a k ∧ DisjointRead (s.regs 10) n a k ∧ Below s a k

/-- A0 is an aligned hash receiver. -/
def Receiver (p : Permissions) (s : State) : Prop :=
  (s.regs 10).toNat % 8 = 0 ∧ Span p.readable (s.regs 10) 104 ∧
    Span p.writable (s.regs 10) 104 ∧ Below s (s.regs 10) 104

/-- The further conditions of each service. -/
def Service.needs (p : Permissions) (s : State) : Service → Prop
  | .construct | .reset | .count => Receiver p s
  | .write => Receiver p s ∧ Source p s (s.regs 11) (s.regs 12).toNat 104
  | .finalize => Receiver p s ∧ Span p.writable (s.regs 11) 32 ∧
      DisjointRead (s.regs 10) 104 (s.regs 11) 32 ∧ Below s (s.regs 11) 32
  | .output => Receiver p s ∧ (s.regs 12).toNat % 8 = 0 ∧ Source p s (s.regs 12) 32 104 ∧
      Source p s (scriptData s.mem (s.regs 12)) (scriptLength s.mem (s.regs 12)) 104
  | .copy => Span p.writable (s.regs 10) (s.regs 12).toNat ∧
      Below s (s.regs 10) (s.regs 12).toNat ∧
      Source p s (s.regs 11) (s.regs 12).toNat (s.regs 12).toNat
  | .fill => Span p.writable (s.regs 10) (s.regs 12).toNat ∧
      Below s (s.regs 10) (s.regs 12).toNat

/-- The ranges that each service may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .finalize => [(s.regs 2 - 4096, 4096), (s.regs 10, 104), (s.regs 11, 32)]
  | .copy | .fill => [(s.regs 2 - 4096, 4096), (s.regs 10, (s.regs 12).toNat)]
  | _ => [(s.regs 2 - 4096, 4096), (s.regs 10, 104)]

/-- What each service computes. Write, Reset, memcpy and memset also
return A0. -/
def Service.effect (s t : State) : Service → Prop
  | .construct => Buffered t.mem (s.regs 10) []
  | .reset => Buffered t.mem (s.regs 10) [] ∧ t.regs 10 = s.regs 10
  | .write => Absorbed s.mem t.mem (s.regs 10) (ShaReply.argument s.mem (s.regs 11) (s.regs 12)) ∧
      t.regs 10 = s.regs 10
  | .count => Absorbed s.mem t.mem (s.regs 10)
      (CompactSize.encode (UInt64.ofBitVec (s.regs 11)))
  | .output => Absorbed s.mem t.mem (s.regs 10) (outputBytes s.mem (s.regs 11) (s.regs 12))
  | .finalize => ∀ bytes, Buffered s.mem (s.regs 10) bytes →
      ShaReply.argument t.mem (s.regs 11) 32 = Sha256.sha256 bytes
  | .copy => ShaReply.argument t.mem (s.regs 10) (s.regs 12) =
      ShaReply.argument s.mem (s.regs 11) (s.regs 12) ∧ t.regs 10 = s.regs 10
  | .fill => ShaReply.argument t.mem (s.regs 10) (s.regs 12) =
      List.replicate (s.regs 12).toNat (UInt8.ofBitVec ((s.regs 11).truncate 8)) ∧
      t.regs 10 = s.regs 10

/-- The contract for the eight services. The effect is the one of the
service at the current program counter. -/
def library (p : Permissions) : Library where
  ready s := ∃ k, Entry p s k ∧ k.needs p s
  reply s t := Back s t ∧ ∀ k : Service, s.pc = k.base → Changes (k.writes s) s.mem t.mem ∧
    k.effect s t

/-- One reply for a given final memory. -/
private def respond (s : State) (m : Memory) : State := ⟨s.regs 1, s.regs, m⟩

/-- A byte string can be placed at any address. -/
private theorem placed (m : Memory) (a len : Word) (bytes : List UInt8)
    (size : bytes.length = len.toNat) :
    Changes [(a, len.toNat)] m (Core.Sha.install m a bytes) ∧
      ShaReply.argument (Core.Sha.install m a bytes) a len = bytes := by
  have fit : bytes.length < 2 ^ 64 := size ▸ len.isLt
  constructor
  · rw [← size]
    exact Changes.framed (Core.Sha.installFramed _ _ _) (by simp)
  · refine ShaReply.reads ?_ fit (Core.Sha.installed m a fit)
    rw [size, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies {p : Permissions} {s : State} (h : (library p).ready s) :
    ∃ t, (library p).reply s t := by
  obtain ⟨k, entry, needs⟩ := h
  suffices ∃ m, Changes (k.writes s) s.mem m ∧ k.effect s (respond s m) by
    obtain ⟨m, writes, effect⟩ := this
    refine ⟨respond s m, ⟨rfl, rfl, fun _ _ => rfl⟩, fun j pc => ?_⟩
    obtain rfl := Service.base_inj (entry.pc.symm.trans pc)
    exact ⟨writes, effect⟩
  have absorbs (input : List UInt8) :
      Changes [(s.regs 2 - 4096, 4096), (s.regs 10, 104)] s.mem
        (Core.Sha.absorb s.mem (s.regs 10) input) ∧
      Absorbed s.mem (Core.Sha.absorb s.mem (s.regs 10) input) (s.regs 10) input :=
    ⟨Changes.framed (Core.Sha.absorbFramed _ _ _) (by simp),
      fun _ prior fits => prior.absorb fits⟩
  have fresh : Changes [(s.regs 2 - 4096, 4096), (s.regs 10, 104)] s.mem
      (Core.Sha.reset s.mem (s.regs 10)) :=
    Changes.framed (Core.Sha.resetFramed _ _) (by simp)
  cases k with
  | construct => exact ⟨_, fresh, Core.Sha.reset_buffered _ _⟩
  | reset => exact ⟨_, fresh, Core.Sha.reset_buffered _ _, rfl⟩
  | write => exact ⟨_, (absorbs _).1, (absorbs _).2, rfl⟩
  | count => exact ⟨_, absorbs _⟩
  | output => exact ⟨_, absorbs _⟩
  | copy =>
    have := placed s.mem (s.regs 10) (s.regs 12)
      (ShaReply.argument s.mem (s.regs 11) (s.regs 12)) (by simp [ShaReply.argument])
    exact ⟨_, this.1.mono (by simp [Service.writes]), this.2, rfl⟩
  | fill =>
    have := placed s.mem (s.regs 10) (s.regs 12)
      (List.replicate (s.regs 12).toNat (UInt8.ofBitVec ((s.regs 11).truncate 8))) (by simp)
    exact ⟨_, this.1.mono (by simp [Service.writes]), this.2, rfl⟩
  | finalize =>
    refine ⟨Core.Sha.finalize s.mem (s.regs 10) (s.regs 11), ?_, fun bytes prior => ?_⟩
    · have size : (Sha256.stateBytes (Core.Sha.finish s.mem (s.regs 10))).length = 32 := by
        simp [Sha256.stateBytes, Sha256.wordBytes]
      have digest := Core.Sha.installFramed s.mem (s.regs 11)
        (Sha256.stateBytes (Core.Sha.finish s.mem (s.regs 10)))
      rw [size] at digest
      exact (Changes.framed digest (by simp [Service.writes])).trans
        (Changes.framed (Core.Sha.finalizeFramed _ _ _) (by simp [Service.writes]))
    · have len := Sha256.sha256_length bytes
      exact ShaReply.reads (by rw [len]; rfl) (by rw [len]; decide)
        (prior.digest needs.2.2.1)

end BtcLean.Impl.ISA.RV64.CoreSha
