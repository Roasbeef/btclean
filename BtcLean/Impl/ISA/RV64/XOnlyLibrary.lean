import BtcLean.Impl.ISA.Core.SecpXOnly
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.RV64.XOnlyMapped

/-!
  # The secp256k1 contract of RV64 XOnlyPubKey

  The arithmetic of libsecp256k1 stays outside the proof. This contract
  gives the caller's duties and the result of each function in terms of
  the independent curve specification. The layout of a parsed key is left
  open. A function may change its result and 48 KiB below the stack
  pointer.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point parseXOnly)
open Core.SecpParse
open CoreSha (Back)
open ShaReply (argument)

/-- The stack that a function may use. -/
abbrev depth : Nat := 49152

/-- A range apart from the stack that the call may use. -/
def Below (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 2 - BitVec.ofNat 64 depth) depth a n

/-- The conditions shared by every entry. -/
structure Entry (p : Permissions) (s : State) (k : Service) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = k.base
  /-- The code and the context are mapped. -/
  linked : Linked p s.mem
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The function may use the stack below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - BitVec.ofNat 64 depth) depth ∧
    Span p.writable (s.regs 2 - BitVec.ofNat 64 depth) depth

/-- A source range can be read and lies outside the stack of the call. -/
def Source (p : Permissions) (s : State) (a : Word) (n : Nat) : Prop :=
  Span p.readable a n ∧ Below s a n

/-- The object at `a` represents a parsed key. -/
def Parsed (encode : Point → Vector UInt8 64) (s : State) (a : Word) : Prop :=
  ∃ key point, parseXOnly key = some point ∧ argument s.mem a 64#64 = (encode point).toList

/-- The further conditions of each function. The functions of
libsecp256k1 take the context first. -/
def Service.needs (p : Permissions) (encode : Point → Vector UInt8 64) (s : State) :
    Service → Prop
  | .parse => s.regs 10 = coreRV64SecpContextBase ∧ Span p.writable (s.regs 11) 64 ∧
      Span p.readable (s.regs 11) 64 ∧ Below s (s.regs 11) 64 ∧ Source p s (s.regs 12) 32 ∧
      DisjointRead (s.regs 11) 64 (s.regs 12) 32
  | .verify => s.regs 10 = coreRV64SecpContextBase ∧ Source p s (s.regs 11) 64 ∧
      Source p s (s.regs 12) 32 ∧ s.regs 13 = 32 ∧ Source p s (s.regs 14) 64 ∧
      Parsed encode s (s.regs 14)
  | .tweak => s.regs 10 = coreRV64SecpContextBase ∧ Source p s (s.regs 11) 32 ∧
      (s.regs 12 = 0 ∨ s.regs 12 = 1) ∧ Source p s (s.regs 13) 64 ∧ Source p s (s.regs 14) 32 ∧
      Parsed encode s (s.regs 13)
  | .move => Span p.writable (s.regs 10) (s.regs 12).toNat ∧
      Below s (s.regs 10) (s.regs 12).toNat ∧ Source p s (s.regs 11) (s.regs 12).toNat

/-- The stack range that a function may change. -/
def scratch (s : State) : Word × Nat := (s.regs 2 - BitVec.ofNat 64 depth, depth)

/-- The ranges that each function may change. -/
def Service.writes (s : State) : Service → List (Word × Nat)
  | .parse => [scratch s, (s.regs 11, 64)]
  | .verify | .tweak => [scratch s]
  | .move => [scratch s, (s.regs 10, (s.regs 12).toNat)]

/-- What each function computes. -/
def Service.effect (encode : Point → Vector UInt8 64) (s t : State) : Service → Prop
  | .parse => ∃ code, t.regs 10 = word code ∧
      XOnlyResult encode (argument s.mem (s.regs 12) 32#64) code
        (argument t.mem (s.regs 11) 64#64)
  | .verify => ∃ code, t.regs 10 = word code ∧
      SchnorrResult encode (argument s.mem (s.regs 14) 64#64) (argument s.mem (s.regs 12) 32#64)
        (argument s.mem (s.regs 11) 64#64) code
  | .tweak => ∃ code, t.regs 10 = word code ∧
      TweakResult encode (argument s.mem (s.regs 13) 64#64) (argument s.mem (s.regs 14) 32#64)
        (argument s.mem (s.regs 11) 32#64) (s.regs 12 == 1) code
  | .move => argument t.mem (s.regs 10) (s.regs 12) = argument s.mem (s.regs 11) (s.regs 12) ∧
      t.regs 10 = s.regs 10

/-- The contract for the four functions, selected by the program counter. -/
def library (p : Permissions) (encode : Point → Vector UInt8 64) : Library where
  ready s := ∃ k, Entry p s k ∧ k.needs p encode s
  reply s t := Back s t ∧ ∀ k : Service, s.pc = k.base →
    Changes (k.writes s) s.mem t.mem ∧ k.effect encode s t

variable {p : Permissions} {encode : Point → Vector UInt8 64} {s : State}

/-- One reply with a given result and memory. -/
private def respond (s : State) (a : Word) (m : Memory) : State :=
  ⟨s.regs 1, fun j => if j = 10 then a else s.regs j, m⟩

private theorem respond_back (s : State) (a : Word) (m : Memory) : Back s (respond s a m) := by
  refine ⟨rfl, rfl, fun j mem => ?_⟩
  have : j ≠ 10 := by rintro rfl; revert mem; decide
  simp [respond, this]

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
  obtain ⟨k, entry, needs⟩ := h
  suffices ∃ a m, Changes (k.writes s) s.mem m ∧ k.effect encode s (respond s a m) by
    obtain ⟨a, m, writes, effect⟩ := this
    refine ⟨respond s a m, respond_back s a m, fun j pc => ?_⟩
    obtain rfl := Service.base_inj (entry.pc.symm.trans pc)
    exact ⟨writes, effect⟩
  cases k with
  | parse =>
    have := placed s.mem (s.regs 11) 64#64
      (xonlyOutput encode (argument s.mem (s.regs 12) 32#64)) (xonlyOutput_length _ _)
    exact ⟨_, _, this.1.mono (by simp [Service.writes]), _, rfl, rfl, this.2⟩
  | verify =>
    obtain ⟨-, -, -, -, -, key, point, at_, obj⟩ := needs
    exact ⟨_, s.mem, Changes.refl, _, rfl, key, point, at_, obj, rfl⟩
  | tweak =>
    obtain ⟨-, -, -, -, -, key, point, at_, obj⟩ := needs
    exact ⟨_, s.mem, Changes.refl, _, rfl, key, point, at_, obj, rfl⟩
  | move =>
    have := placed s.mem (s.regs 10) (s.regs 12)
      (argument s.mem (s.regs 11) (s.regs 12)) (by simp [argument])
    exact ⟨_, _, this.1.mono (by simp [Service.writes]), this.2, rfl⟩

end BtcLean.Impl.ISA.RV64.XOnly
