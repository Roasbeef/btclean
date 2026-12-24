import BtcLean.Impl.ISA.Core.SecpObjects
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.X86.SecpMapped

/-!
  # The secp256k1 contract of x86-64 Core

  The arithmetic of libsecp256k1 stays outside the proof. This contract
  gives the caller's duties and the result of each function in terms of
  the independent curve specification. The layout of a parsed key and of
  a parsed signature is left open. A function may change its result and
  48 KiB below the return link.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point groupOrder parseSec1)
open Core.SecpParse
open CoreSha (Back)

/-- The stack that a secp256k1 function may use. -/
def secpStack : Nat := 49152

/-- A range apart from the stack of the function and its return link. -/
def ClearOfCall (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 4 - BitVec.ofNat 64 secpStack) (secpStack + 8) a n

/-- The conditions of each function. The context is the first argument.
The result object is the second. -/
def SecpService.needs (p : Permissions) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) (s : State) : SecpService → Prop
  | .key => UserSpan p.writable (s.regs 6) 64 ∧ ClearOfCall s (s.regs 6) 64 ∧
      UserSpan p.readable (s.regs 2) (s.regs 1).toNat ∧ ClearOfCall s (s.regs 2) (s.regs 1).toNat ∧
      DisjointRead (s.regs 6) 64 (s.regs 2) (s.regs 1).toNat
  | .compact => UserSpan p.writable (s.regs 6) 64 ∧ ClearOfCall s (s.regs 6) 64 ∧
      UserSpan p.readable (s.regs 2) 64 ∧ ClearOfCall s (s.regs 2) 64 ∧
      DisjointRead (s.regs 6) 64 (s.regs 2) 64
  | .normalize => UserSpan p.writable (s.regs 6) 64 ∧ UserSpan p.readable (s.regs 6) 64 ∧
      ClearOfCall s (s.regs 6) 64 ∧ s.regs 2 = s.regs 6 ∧
      ∃ a b, a < groupOrder ∧ b < groupOrder ∧
        ShaReply.argument s.mem (s.regs 6) 64 = (sig a b).toList
  | .verify => UserSpan p.readable (s.regs 6) 64 ∧ ClearOfCall s (s.regs 6) 64 ∧
      UserSpan p.readable (s.regs 2) 32 ∧ ClearOfCall s (s.regs 2) 32 ∧
      UserSpan p.readable (s.regs 1) 64 ∧ ClearOfCall s (s.regs 1) 64 ∧
      ∃ key point a b, parseSec1 key = some point ∧ a < groupOrder ∧ b ≤ groupOrder / 2 ∧
        ShaReply.argument s.mem (s.regs 1) 64 = (encode point).toList ∧
        ShaReply.argument s.mem (s.regs 6) 64 = (sig a b).toList

/-- The stack range that a function may change. -/
def secpScratch (s : State) : Word × Nat := (s.regs 4 - BitVec.ofNat 64 secpStack, secpStack)

/-- A status in EAX and 64 bytes at the second argument. -/
def SecpWritten (s t : State) (result : Nat → List UInt8 → Prop) : Prop :=
  Changes [secpScratch s, (s.regs 6, 64)] s.mem t.mem ∧
  ∃ code, (t.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
    result code (ShaReply.argument t.mem (s.regs 6) 64)

/-- What each function computes. -/
def SecpService.effect (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (s t : State) : SecpService → Prop
  | .key => SecpWritten s t
      (KeyResult encode (ShaReply.argument s.mem (s.regs 2) (s.regs 1)))
  | .compact => SecpWritten s t (CompactResult sig (ShaReply.argument s.mem (s.regs 2) 64))
  | .normalize => SecpWritten s t fun code output =>
      ∃ a b, NormalizeResult sig a b (ShaReply.argument s.mem (s.regs 6) 64) code output
  | .verify => Changes [secpScratch s] s.mem t.mem ∧
      ∃ point a b code, (t.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
        VerifyResult encode sig point a b (ShaReply.argument s.mem (s.regs 1) 64)
          (ShaReply.argument s.mem (s.regs 6) 64) (ShaReply.argument s.mem (s.regs 2) 32) code

/-- The contract for the four functions, selected by the program counter. -/
def secpLibrary (p : Permissions) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) : Library where
  ready s := ∃ k : SecpService, s.pc = k.base ∧ SecpMapped p s.mem ∧ SysVEntry p secpStack s ∧
    s.regs 7 = coreAMD64SecpContextBase ∧ k.needs p encode sig s
  reply s t := Back s t ∧ ∀ k : SecpService, s.pc = k.base → k.effect encode sig s t

variable {p : Permissions} {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {s : State}

/-- One reply with a given status and memory. -/
private def respond (s : State) (code : Nat) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then BitVec.ofNat 64 code
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem respond_back (s : State) (code : Nat) (m : Memory) : Back s (respond s code m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem respond_code (s : State) (code : Nat) (m : Memory) :
    ((respond s code m).regs 0).truncate 32 = BitVec.ofNat 32 code := by
  simp [respond, BitVec.truncate]

private theorem respond_written (s : State) {code : Nat} {output : List UInt8}
    (size : output.length = 64) {result : Nat → List UInt8 → Prop} (good : result code output) :
    SecpWritten s (respond s code (Core.Sha.install s.mem (s.regs 6) output)) result := by
  have frame := Core.Sha.installFramed s.mem (s.regs 6) output
  rw [size] at frame
  refine ⟨Changes.framed frame (by simp), code, respond_code _ _ _, ?_⟩
  have read : ShaReply.argument (Core.Sha.install s.mem (s.regs 6) output) (s.regs 6) 64 = output :=
    ShaReply.reads (by rw [size]; rfl) (by omega) (Core.Sha.installed _ _ (by omega))
  exact (congrArg (result code) read).mpr good

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem secpLibrary_replies (h : (secpLibrary p encode sig).ready s) :
    ∃ t, (secpLibrary p encode sig).reply s t := by
  obtain ⟨k, pc, -, -, -, needs⟩ := h
  suffices ∃ code m, k.effect encode sig s (respond s code m) by
    obtain ⟨code, m, effect⟩ := this
    refine ⟨respond s code m, respond_back s code m, fun j at_ => ?_⟩
    obtain rfl := SecpService.base_inj (pc.symm.trans at_)
    exact effect
  cases k with
  | key => exact ⟨_, _, respond_written s (keyOutput_length encode _) (keyResult encode _)⟩
  | compact =>
    have good := compactResult sig (input := ShaReply.argument s.mem (s.regs 2) 64)
      (by simp [ShaReply.argument])
    exact ⟨_, _, respond_written s good.2 good.1⟩
  | normalize =>
    obtain ⟨-, -, -, -, a, b, ha, hb, input⟩ := needs
    have good : NormalizeResult sig a b (ShaReply.argument s.mem (s.regs 6) 64) _ _ :=
      input ▸ normalizeResult sig ha hb
    have := respond_written s (Vector.length_toList ..) (result := fun code output =>
      ∃ a b, NormalizeResult sig a b (ShaReply.argument s.mem (s.regs 6) 64) code output)
      ⟨a, b, good⟩
    exact ⟨_, _, this⟩
  | verify =>
    obtain ⟨-, -, -, -, -, -, key, point, a, b, parsed, ha, low, k1, k6⟩ := needs
    refine ⟨verifyCode point a b (ShaReply.argument s.mem (s.regs 2) 32), s.mem,
      fun _ _ => rfl, point, a, b, _, respond_code _ _ _, ?_⟩
    rw [k1, k6]
    exact verifyResult encode sig parsed ha low (by simp [ShaReply.argument])

end BtcLean.Impl.ISA.X86
