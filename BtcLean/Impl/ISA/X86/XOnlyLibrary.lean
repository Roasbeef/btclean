import BtcLean.Impl.ISA.Core.SecpXOnly
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.X86.SecpLibrary
import BtcLean.Impl.ISA.X86.XOnlyMapped

/-!
  # The secp256k1 contract of x86-64 XOnlyPubKey

  The arithmetic of libsecp256k1 stays outside the proof. This contract
  gives the caller's duties and the result of each function in terms of
  the independent curve specification. The layout of a parsed key is left
  open. A function may change its result and 48 KiB below the return link.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point parseXOnly)
open Core.SecpParse
open CoreSha (Back)
open ShaReply (argument)

/-- A source range can be read and lies outside the stack of the call. -/
def Source (p : Permissions) (s : State) (a : Word) (n : Nat) : Prop :=
  UserSpan p.readable a n ∧ ClearOfCall s a n

/-- The object at `a` represents a parsed key. -/
def Parsed (encode : Point → Vector UInt8 64) (s : State) (a : Word) : Prop :=
  ∃ key point, parseXOnly key = some point ∧ argument s.mem a 64#64 = (encode point).toList

/-- The further conditions of each function. The functions of
libsecp256k1 take the context first. -/
def Service.needs (p : Permissions) (encode : Point → Vector UInt8 64) (s : State) :
    Service → Prop
  | .parse => s.regs 7 = coreAMD64SecpContextBase ∧ UserSpan p.writable (s.regs 6) 64 ∧
      ClearOfCall s (s.regs 6) 64 ∧ Source p s (s.regs 2) 32 ∧
      DisjointRead (s.regs 6) 64 (s.regs 2) 32
  | .verify => s.regs 7 = coreAMD64SecpContextBase ∧ Source p s (s.regs 6) 64 ∧
      Source p s (s.regs 2) 32 ∧ s.regs 1 = 32 ∧ Source p s (s.regs 8) 64 ∧
      Parsed encode s (s.regs 8)
  | .tweak => s.regs 7 = coreAMD64SecpContextBase ∧ Source p s (s.regs 6) 32 ∧
      ((s.regs 2).truncate 32 = 0#32 ∨ (s.regs 2).truncate 32 = 1#32) ∧
      Source p s (s.regs 1) 64 ∧ Source p s (s.regs 8) 32 ∧ Parsed encode s (s.regs 1)
  | .move => UserSpan p.writable (s.regs 7) (s.regs 2).toNat ∧
      ClearOfCall s (s.regs 7) (s.regs 2).toNat ∧ Source p s (s.regs 6) (s.regs 2).toNat

/-- The ranges that each function may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .parse => [secpScratch s, (s.regs 6, 64)]
  | .verify | .tweak => [secpScratch s]
  | .move => [secpScratch s, (s.regs 7, (s.regs 2).toNat)]

/-- What each function computes. A status is in EAX. -/
def Service.effect (encode : Point → Vector UInt8 64) (s t : State) : Service → Prop
  | .parse => ∃ code, (t.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
      XOnlyResult encode (argument s.mem (s.regs 2) 32#64) code
        (argument t.mem (s.regs 6) 64#64)
  | .verify => ∃ code, (t.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
      SchnorrResult encode (argument s.mem (s.regs 8) 64#64) (argument s.mem (s.regs 2) 32#64)
        (argument s.mem (s.regs 6) 64#64) code
  | .tweak => ∃ code, (t.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
      TweakResult encode (argument s.mem (s.regs 1) 64#64) (argument s.mem (s.regs 8) 32#64)
        (argument s.mem (s.regs 6) 32#64) ((s.regs 2).truncate 32 == 1#32) code
  | .move => argument t.mem (s.regs 7) (s.regs 2) = argument s.mem (s.regs 6) (s.regs 2) ∧
      t.regs 0 = s.regs 7

/-- The contract for the four functions, selected by the program counter. -/
def library (p : Permissions) (encode : Point → Vector UInt8 64) : Library where
  ready s := ∃ k : Service, s.pc = k.base ∧ Linked p s.mem ∧ SysVEntry p secpStack s ∧
    k.needs p encode s
  reply s t := Back s t ∧ ∀ k : Service, s.pc = k.base →
    Changes (k.writes s) s.mem t.mem ∧ k.effect encode s t

variable {p : Permissions} {encode : Point → Vector UInt8 64} {s : State}

/-- One reply with a given result and memory. -/
private def respond (s : State) (a : Word) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then a
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem respond_back (s : State) (a : Word) (m : Memory) : Back s (respond s a m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem respond_code (s : State) (code : Nat) (m : Memory) :
    ((respond s (BitVec.ofNat 64 code) m).regs 0).truncate 32 = BitVec.ofNat 32 code := by
  simp [respond, BitVec.truncate]

/-- A byte string can be placed at any address. -/
private theorem placed (m : Memory) (a len : Word) (bytes : List UInt8)
    (size : bytes.length = len.toNat) :
    Changes [(a, len.toNat)] m (Core.Sha.install m a bytes) ∧
      argument (Core.Sha.install m a bytes) a len = bytes := by
  have fit : bytes.length < 2 ^ 64 := size ▸ len.isLt
  constructor
  · rw [← size]
    exact Changes.framed (Core.Sha.installFramed _ _ _) (by simp)
  · refine ShaReply.reads ?_ fit (Core.Sha.installed m a fit)
    rw [size, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (h : (library p encode).ready s) : ∃ t, (library p encode).reply s t := by
  obtain ⟨k, at_, -, -, needs⟩ := h
  suffices ∃ a m, Changes (k.writes s) s.mem m ∧ k.effect encode s (respond s a m) by
    obtain ⟨a, m, writes, effect⟩ := this
    refine ⟨respond s a m, respond_back s a m, fun j pc => ?_⟩
    obtain rfl := Service.base_inj (at_.symm.trans pc)
    exact ⟨writes, effect⟩
  cases k with
  | parse =>
    have := placed s.mem (s.regs 6) 64#64
      (xonlyOutput encode (argument s.mem (s.regs 2) 32#64)) (xonlyOutput_length _ _)
    exact ⟨_, _, this.1.mono (by simp [Service.writes]), _, respond_code _ _ _, rfl, this.2⟩
  | verify =>
    obtain ⟨-, -, -, -, -, key, point, at_, obj⟩ := needs
    exact ⟨_, s.mem, Changes.refl, _, respond_code _ _ _, key, point, at_, obj, rfl⟩
  | tweak =>
    obtain ⟨-, -, -, -, -, key, point, at_, obj⟩ := needs
    exact ⟨_, s.mem, Changes.refl, _, respond_code _ _ _, key, point, at_, obj, rfl⟩
  | move =>
    have := placed s.mem (s.regs 7) (s.regs 2)
      (argument s.mem (s.regs 6) (s.regs 2)) (by simp [argument])
    exact ⟨_, _, this.1.mono (by simp [Service.writes]), this.2, rfl⟩

end BtcLean.Impl.ISA.X86.XOnly
